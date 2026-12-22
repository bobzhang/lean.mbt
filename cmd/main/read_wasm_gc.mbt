// `@fs.open` is not available on wasm-gc, and `@fs.read_file_to_string` builds
// the whole file as one string, which exceeds the engine's array size limit on
// large exports. These are the host functions `@fs` itself uses on wasm-gc
// (provided by `moonrun`); calling them directly lets the bytes go to the
// parser in chunks. The host still loads the whole file, and hands it over one
// byte per call, so reading dominates the time on this backend.

///|
#external
priv type HostString

///|
#external
priv type HostStringBuilder

///|
#external
priv type HostStringReader

///|
#external
priv type HostBytes

///|
#external
priv type HostBytesReader

///|
fn begin_create_string() -> HostStringBuilder = "__moonbit_fs_unstable" "begin_create_string"

///|
fn string_append_char(b : HostStringBuilder, c : Char) = "__moonbit_fs_unstable" "string_append_char"

///|
fn finish_create_string(b : HostStringBuilder) -> HostString = "__moonbit_fs_unstable" "finish_create_string"

///|
fn begin_read_string(s : HostString) -> HostStringReader = "__moonbit_fs_unstable" "begin_read_string"

///|
fn string_read_char(r : HostStringReader) -> Int32 = "__moonbit_fs_unstable" "string_read_char"

///|
fn finish_read_string(r : HostStringReader) = "__moonbit_fs_unstable" "finish_read_string"

///|
/// Loads the file on the host side; -1 on failure.
fn host_read_file(path : HostString) -> Int32 = "__moonbit_fs_unstable" "read_file_to_bytes_new"

///|
fn host_file_content() -> HostBytes = "__moonbit_fs_unstable" "get_file_content"

///|
fn host_error_message() -> HostString = "__moonbit_fs_unstable" "get_error_message"

///|
fn begin_read_bytes(b : HostBytes) -> HostBytesReader = "__moonbit_fs_unstable" "begin_read_byte_array"

///|
/// The next byte, or -1 at the end.
fn read_byte(r : HostBytesReader) -> Int32 = "__moonbit_fs_unstable" "byte_array_read_byte"

///|
fn finish_read_bytes(r : HostBytesReader) = "__moonbit_fs_unstable" "finish_read_byte_array"

///|
fn to_host_string(s : String) -> HostString {
  let b = begin_create_string()
  for i in 0..<s.length() {
    string_append_char(b, UInt16::unsafe_to_char(s.code_unit_at(i)))
  }
  finish_create_string(b)
}

///|
fn from_host_string(s : HostString) -> String {
  let buf = StringBuilder()
  let r = begin_read_string(s)
  while true {
    let c = string_read_char(r)
    if c == -1 {
      break
    }
    buf.write_char(Int32::unsafe_to_char(c))
  }
  finish_read_string(r)
  buf.to_string()
}

///|
/// Parse an export file, passing it to the parser in 1 MiB chunks.
fn read_export(path : String) -> @export.ExportedEnv raise {
  if host_read_file(to_host_string(path)) == -1 {
    raise ReadError(from_host_string(host_error_message()))
  }
  let reader = begin_read_bytes(host_file_content())
  defer finish_read_bytes(reader)
  let parser = @export.Parser::new()
  let buf : Array[Byte] = Array::make(1 << 20, b'\x00')
  let mut n = 0
  while true {
    let b = read_byte(reader)
    if b == -1 {
      break
    }
    buf[n] = b.to_byte()
    n += 1
    if n == buf.length() {
      parser.feed_chunk(buf[:])
      n = 0
    }
  }
  parser.feed_chunk(buf[:n])
  parser.end_input()
  parser.finish()
}
