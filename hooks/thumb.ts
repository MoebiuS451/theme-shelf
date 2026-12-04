// Small pictures from big ones, with nothing but the language: a PNG, or the first frame of a GIF, decoded, shrunk
// and written again as a PNG whose bytes fit an Svg's data URI. A desktop pane has no image element, and an Svg drawn
// as an image loads nothing from the network, so a preview must travel inside the markup itself.

export type Picture = { width: number; height: number; rgb: Uint8Array }

// ---- inflate (RFC 1951), table driven ----

type Table = { codes: Int32Array; bits: number }

const LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
const LENGTH_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
const DIST_BASE = [
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193,
  12289, 16385, 24577,
]
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]
const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

// A lookup on the next `bits` bits (least significant first): symbol << 4 | code length.
function table(lengths: ArrayLike<number>): Table {
  let bits = 0
  for (let i = 0; i < lengths.length; i++) {
    bits = Math.max(bits, lengths[i]!)
  }
  bits = Math.max(bits, 1)
  const count = new Int32Array(16)
  for (let i = 0; i < lengths.length; i++) {
    count[lengths[i]!]!++
  }
  count[0] = 0
  const next = new Int32Array(16)
  let code = 0
  for (let len = 1; len < 16; len++) {
    code = (code + count[len - 1]!) << 1
    next[len] = code
  }
  const codes = new Int32Array(1 << bits).fill(-1)
  for (let sym = 0; sym < lengths.length; sym++) {
    const len = lengths[sym]!
    if (!len) {
      continue
    }
    let c = next[len]!++
    // reverse the code: deflate packs Huffman codes from their top bit
    let rev = 0
    for (let i = 0; i < len; i++) {
      rev = (rev << 1) | (c & 1)
      c >>= 1
    }
    for (let i = rev; i < 1 << bits; i += 1 << len) {
      codes[i] = (sym << 4) | len
    }
  }
  return { codes, bits }
}

export function inflate(src: Uint8Array, start = 0): Uint8Array {
  let pos = start
  let buf = 0
  let cnt = 0
  let out = new Uint8Array(Math.max(1024, src.length * 4))
  let at = 0
  const need = (n: number) => {
    while (cnt < n) {
      if (pos >= src.length) {
        throw new Error('inflate: the data ends early')
      }
      buf |= src[pos++]! << cnt
      cnt += 8
    }
  }
  const take = (n: number) => {
    if (n === 0) {
      return 0
    }
    need(n)
    const v = buf & ((1 << n) - 1)
    buf >>>= n
    cnt -= n
    return v
  }
  const sym = (t: Table) => {
    // near the end there may be fewer bits than the table is wide: pad with zeros
    while (cnt < t.bits && pos < src.length) {
      buf |= src[pos++]! << cnt
      cnt += 8
    }
    const e = t.codes[buf & ((1 << t.bits) - 1)]!
    if (e < 0) {
      throw new Error('inflate: a bad code')
    }
    const len = e & 15
    buf >>>= len
    cnt -= len
    return e >> 4
  }
  const room = (n: number) => {
    if (at + n > out.length) {
      const bigger = new Uint8Array(Math.max(out.length * 2, at + n))
      bigger.set(out)
      out = bigger
    }
  }

  const fixedLit = new Uint8Array(288)
  fixedLit.fill(8, 0, 144)
  fixedLit.fill(9, 144, 256)
  fixedLit.fill(7, 256, 280)
  fixedLit.fill(8, 280, 288)
  const fixed = { lit: table(fixedLit), dist: table(new Uint8Array(30).fill(5)) }

  let isLast = 0
  while (!isLast) {
    isLast = take(1)
    const type = take(2)
    if (type === 0) {
      buf = 0
      cnt = 0
      const len = src[pos]! | (src[pos + 1]! << 8)
      pos += 4
      room(len)
      out.set(src.subarray(pos, pos + len), at)
      at += len
      pos += len
      continue
    }
    let lit = fixed.lit
    let dist = fixed.dist
    if (type === 2) {
      const hlit = take(5) + 257
      const hdist = take(5) + 1
      const hclen = take(4) + 4
      const cl = new Uint8Array(19)
      for (let i = 0; i < hclen; i++) {
        cl[ORDER[i]!] = take(3)
      }
      const clt = table(cl)
      const lens = new Uint8Array(hlit + hdist)
      for (let i = 0; i < hlit + hdist; ) {
        const s = sym(clt)
        if (s < 16) {
          lens[i++] = s
        } else if (s === 16) {
          const prev = lens[i - 1] ?? 0
          for (let r = take(2) + 3; r > 0; r--) lens[i++] = prev
        } else if (s === 17) {
          i += take(3) + 3
        } else {
          i += take(7) + 11
        }
      }
      lit = table(lens.subarray(0, hlit))
      dist = table(lens.subarray(hlit))
    } else if (type !== 1) {
      throw new Error('inflate: a bad block')
    }
    for (;;) {
      const s = sym(lit)
      if (s < 256) {
        room(1)
        out[at++] = s
      } else if (s === 256) {
        break
      } else {
        const li = s - 257
        const len = LENGTH_BASE[li]! + take(LENGTH_EXTRA[li]!)
        const di = sym(dist)
        const back = DIST_BASE[di]! + take(DIST_EXTRA[di]!)
        room(len)
        for (let i = 0; i < len; i++) {
          out[at] = out[at - back]!
          at++
        }
      }
    }
  }
  return out.subarray(0, at)
}

// ---- PNG ----

const u32 = (b: Uint8Array, i: number) => ((b[i]! << 24) | (b[i + 1]! << 16) | (b[i + 2]! << 8) | b[i + 3]!) >>> 0

export function decodePng(b: Uint8Array, background = [27, 33, 64]): Picture {
  if (u32(b, 0) !== 0x89504e47) {
    throw new Error('png: not a PNG')
  }
  let width = 0
  let height = 0
  let depth = 8
  let color = 2
  let interlace = 0
  let palette: Uint8Array = new Uint8Array(0)
  let alpha: Uint8Array = new Uint8Array(0)
  const parts: Uint8Array[] = []
  let size = 0
  for (let i = 8; i + 8 <= b.length; ) {
    const len = u32(b, i)
    const type = String.fromCharCode(b[i + 4]!, b[i + 5]!, b[i + 6]!, b[i + 7]!)
    const data = b.subarray(i + 8, i + 8 + len)
    if (type === 'IHDR') {
      width = u32(data, 0)
      height = u32(data, 4)
      depth = data[8]!
      color = data[9]!
      interlace = data[12]!
    } else if (type === 'PLTE') {
      palette = data
    } else if (type === 'tRNS') {
      alpha = data
    } else if (type === 'IDAT') {
      parts.push(data)
      size += data.length
    } else if (type === 'IEND') {
      break
    }
    i += 12 + len
  }
  if (interlace) {
    throw new Error('png: interlaced')
  }
  const z = new Uint8Array(size)
  let o = 0
  for (const p of parts) {
    z.set(p, o)
    o += p.length
  }
  const raw = inflate(z, 2)
  const channels = color === 0 ? 1 : color === 2 ? 3 : color === 3 ? 1 : color === 4 ? 2 : 4
  const bpp = Math.max(1, (channels * depth) >> 3)
  const stride = Math.ceil((width * channels * depth) / 8)
  const rgb = new Uint8Array(width * height * 3)
  let prev = new Uint8Array(stride)
  let line = new Uint8Array(stride)
  const sample = (row: Uint8Array, x: number, c: number) => {
    if (depth === 8) return row[x * channels + c]!
    if (depth === 16) return row[(x * channels + c) * 2]!
    const per = 8 / depth
    const byte = row[Math.floor(x / per)]!
    const shift = 8 - depth * ((x % per) + 1)
    const v = (byte >> shift) & ((1 << depth) - 1)
    return color === 3 ? v : Math.round((v * 255) / ((1 << depth) - 1))
  }
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)]!
    const src = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1))
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? line[i - bpp]! : 0
      const up = prev[i]!
      const c = i >= bpp ? prev[i - bpp]! : 0
      let v = src[i]!
      if (f === 1) v += a
      else if (f === 2) v += up
      else if (f === 3) v += (a + up) >> 1
      else if (f === 4) {
        const p = a + up - c
        const pa = Math.abs(p - a)
        const pb = Math.abs(p - up)
        const pc = Math.abs(p - c)
        v += pa <= pb && pa <= pc ? a : pb <= pc ? up : c
      }
      line[i] = v & 255
    }
    for (let x = 0; x < width; x++) {
      let r: number
      let g: number
      let bl: number
      let al = 255
      if (color === 3) {
        const k = sample(line, x, 0)
        r = palette[k * 3] ?? 0
        g = palette[k * 3 + 1] ?? 0
        bl = palette[k * 3 + 2] ?? 0
        al = alpha[k] ?? 255
      } else if (color === 0 || color === 4) {
        r = g = bl = sample(line, x, 0)
        if (color === 4) al = sample(line, x, 1)
      } else {
        r = sample(line, x, 0)
        g = sample(line, x, 1)
        bl = sample(line, x, 2)
        if (color === 6) al = sample(line, x, 3)
      }
      const k = (y * width + x) * 3
      rgb[k] = (r * al + background[0]! * (255 - al)) / 255
      rgb[k + 1] = (g * al + background[1]! * (255 - al)) / 255
      rgb[k + 2] = (bl * al + background[2]! * (255 - al)) / 255
    }
    const t = prev
    prev = line
    line = t
  }
  return { width, height, rgb }
}

// ---- GIF, the first frame ----

export function decodeGif(b: Uint8Array, background = [27, 33, 64]): Picture {
  if (String.fromCharCode(b[0]!, b[1]!, b[2]!) !== 'GIF') {
    throw new Error('gif: not a GIF')
  }
  const width = b[6]! | (b[7]! << 8)
  const height = b[8]! | (b[9]! << 8)
  const flags = b[10]!
  let i = 13
  let global: Uint8Array = new Uint8Array(0)
  if (flags & 0x80) {
    const n = 3 << ((flags & 7) + 1)
    global = b.subarray(i, i + n)
    i += n
  }
  let clear = -1
  const rgb = new Uint8Array(width * height * 3)
  for (let k = 0; k < rgb.length; k += 3) {
    rgb[k] = background[0]!
    rgb[k + 1] = background[1]!
    rgb[k + 2] = background[2]!
  }
  while (i < b.length) {
    const block = b[i++]!
    if (block === 0x21) {
      const label = b[i++]!
      if (label === 0xf9 && b[i + 1]! & 1) {
        clear = b[i + 4]!
      }
      while (b[i]) i += b[i]! + 1
      i++
    } else if (block === 0x2c) {
      const left = b[i]! | (b[i + 1]! << 8)
      const top = b[i + 2]! | (b[i + 3]! << 8)
      const w = b[i + 4]! | (b[i + 5]! << 8)
      const h = b[i + 6]! | (b[i + 7]! << 8)
      const f = b[i + 8]!
      i += 9
      let colors: Uint8Array = global
      if (f & 0x80) {
        const n = 3 << ((f & 7) + 1)
        colors = b.subarray(i, i + n)
        i += n
      }
      const minSize = b[i++]!
      const data: number[] = []
      while (i < b.length && b[i]) {
        const n = b[i]!
        for (let j = 1; j <= n; j++) data.push(b[i + j]!)
        i += n + 1
      }
      const index = lzw(data, minSize, w * h)
      const rows = (f & 0x40) !== 0 ? deinterlace(h) : null
      for (let p = 0; p < index.length; p++) {
        const k = index[p]!
        if (k === clear) continue
        const x = left + (p % w)
        const sy = Math.floor(p / w)
        const y = top + (rows ? rows[sy]! : sy)
        if (x >= width || y >= height) continue
        const o = (y * width + x) * 3
        rgb[o] = colors[k * 3] ?? 0
        rgb[o + 1] = colors[k * 3 + 1] ?? 0
        rgb[o + 2] = colors[k * 3 + 2] ?? 0
      }
      return { width, height, rgb }
    } else {
      break
    }
  }
  throw new Error('gif: no frame')
}

function deinterlace(h: number) {
  const rows: number[] = []
  for (const [start, step] of [
    [0, 8],
    [4, 8],
    [2, 4],
    [1, 2],
  ] as const) {
    for (let y = start; y < h; y += step) rows.push(y)
  }
  return rows
}

function lzw(data: number[], minSize: number, count: number) {
  const out = new Uint8Array(count)
  const clearCode = 1 << minSize
  const end = clearCode + 1
  const prefix = new Int32Array(4096)
  const suffix = new Uint8Array(4096)
  const first = new Uint8Array(4096)
  const stack = new Uint8Array(4097)
  let size = minSize + 1
  let next = end + 1
  let old = -1
  let at = 0
  let buf = 0
  let cnt = 0
  let pos = 0
  for (let c = 0; c < clearCode; c++) {
    suffix[c] = c
    first[c] = c
  }
  while (at < count) {
    while (cnt < size) {
      if (pos >= data.length) return out
      buf |= data[pos++]! << cnt
      cnt += 8
    }
    const code = buf & ((1 << size) - 1)
    buf >>>= size
    cnt -= size
    if (code === clearCode) {
      size = minSize + 1
      next = end + 1
      old = -1
      continue
    }
    if (code === end) break
    let top = 0
    let c = code
    if (old >= 0 && code >= next) {
      stack[top++] = first[old]!
      c = old
    }
    while (c > end) {
      stack[top++] = suffix[c]!
      c = prefix[c]!
    }
    stack[top++] = c
    const head = c
    while (top > 0 && at < count) out[at++] = stack[--top]!
    if (old >= 0 && next < 4096) {
      prefix[next] = old
      suffix[next] = head
      first[next] = first[old]!
      next++
      if (next === 1 << size && size < 12) size++
    }
    old = code
  }
  return out
}

// ---- shrink and write ----

// An area average down to at most `maxWidth` wide and `maxArea` pixels.
export function shrink(p: Picture, maxWidth: number, maxArea: number): Picture {
  const scale = Math.min(1, maxWidth / p.width, Math.sqrt(maxArea / (p.width * p.height)))
  const width = Math.max(1, Math.round(p.width * scale))
  const height = Math.max(1, Math.round(p.height * scale))
  const rgb = new Uint8Array(width * height * 3)
  for (let y = 0; y < height; y++) {
    const y0 = Math.floor((y * p.height) / height)
    const y1 = Math.max(y0 + 1, Math.floor(((y + 1) * p.height) / height))
    for (let x = 0; x < width; x++) {
      const x0 = Math.floor((x * p.width) / width)
      const x1 = Math.max(x0 + 1, Math.floor(((x + 1) * p.width) / width))
      let r = 0
      let g = 0
      let b = 0
      let n = 0
      // at most 4 by 4 samples per pixel: enough for a thumbnail, and quick on a big picture
      const sx = Math.max(1, Math.floor((x1 - x0) / 4))
      const sy = Math.max(1, Math.floor((y1 - y0) / 4))
      for (let yy = y0; yy < y1; yy += sy) {
        for (let xx = x0; xx < x1; xx += sx) {
          const k = (yy * p.width + xx) * 3
          r += p.rgb[k]!
          g += p.rgb[k + 1]!
          b += p.rgb[k + 2]!
          n++
        }
      }
      const o = (y * width + x) * 3
      rgb[o] = r / n
      rgb[o + 1] = g / n
      rgb[o + 2] = b / n
    }
  }
  return { width, height, rgb }
}

let crcTable: Uint32Array | undefined
function crc32(b: Uint8Array, from: number, to: number) {
  if (!crcTable) {
    crcTable = new Uint32Array(256)
    for (let n = 0; n < 256; n++) {
      let c = n
      for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1
      crcTable[n] = c >>> 0
    }
  }
  let c = 0xffffffff
  for (let i = from; i < to; i++) c = crcTable[(c ^ b[i]!) & 255]! ^ (c >>> 8)
  return (c ^ 0xffffffff) >>> 0
}

// A PNG of stored (uncompressed) deflate blocks: no compressor needed, and small enough at thumbnail size.
export function encodePng(p: Picture): Uint8Array {
  const stride = p.width * 3 + 1
  const raw = new Uint8Array(stride * p.height)
  for (let y = 0; y < p.height; y++) {
    raw.set(p.rgb.subarray(y * p.width * 3, (y + 1) * p.width * 3), y * stride + 1)
  }
  const blocks = Math.max(1, Math.ceil(raw.length / 65535))
  const z = new Uint8Array(2 + raw.length + blocks * 5 + 4)
  z[0] = 0x78
  z[1] = 0x01
  let o = 2
  for (let i = 0; i < blocks; i++) {
    const part = raw.subarray(i * 65535, Math.min(raw.length, (i + 1) * 65535))
    z[o++] = i === blocks - 1 ? 1 : 0
    z[o++] = part.length & 255
    z[o++] = part.length >> 8
    z[o++] = ~part.length & 255
    z[o++] = (~part.length >> 8) & 255
    z.set(part, o)
    o += part.length
  }
  let s1 = 1
  let s2 = 0
  for (let i = 0; i < raw.length; i++) {
    s1 = (s1 + raw[i]!) % 65521
    s2 = (s2 + s1) % 65521
  }
  const adler = ((s2 << 16) | s1) >>> 0
  z[o++] = adler >>> 24
  z[o++] = (adler >> 16) & 255
  z[o++] = (adler >> 8) & 255
  z[o++] = adler & 255

  const chunks: [string, Uint8Array][] = [
    ['IHDR', new Uint8Array([...be32(p.width), ...be32(p.height), 8, 2, 0, 0, 0])],
    ['IDAT', z.subarray(0, o)],
    ['IEND', new Uint8Array(0)],
  ]
  let total = 8
  for (const [, d] of chunks) total += 12 + d.length
  const out = new Uint8Array(total)
  out.set([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])
  let at = 8
  for (const [type, d] of chunks) {
    out.set(be32(d.length), at)
    for (let k = 0; k < 4; k++) out[at + 4 + k] = type.charCodeAt(k)
    out.set(d, at + 8)
    out.set(be32(crc32(out, at + 4, at + 8 + d.length)), at + 8 + d.length)
    at += 12 + d.length
  }
  return out
}

const be32 = (n: number) => [(n >>> 24) & 255, (n >>> 16) & 255, (n >>> 8) & 255, n & 255]

// The thumbnail of a PNG or GIF, as PNG bytes of at most about `budget`, or undefined for a format it cannot read.
export function thumbnail(bytes: Uint8Array, budget = 90000): Uint8Array | undefined {
  const isPng = bytes[0] === 0x89 && bytes[1] === 0x50
  const isGif = bytes[0] === 0x47 && bytes[1] === 0x49
  if (!isPng && !isGif) {
    return undefined
  }
  const picture = isPng ? decodePng(bytes) : decodeGif(bytes)
  return encodePng(shrink(picture, 320, Math.floor(budget / 3.05)))
}
