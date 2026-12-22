///|
/// Parse an export file in 1 MiB chunks, so the file is never held whole.
fn read_export(path : String) -> @export.ExportedEnv raise {
  let file = @fs.open(path, mode=ReadOnly) catch {
    e => raise ReadError("\{e}")
  }
  defer file.close()
  let parser = @export.Parser::new()
  let buf : Array[Byte] = Array::make(1 << 20, b'\x00')
  while true {
    let n = file.read_into(buf.mut_view()) catch {
      e => raise ReadError("\{e}")
    }
    if n <= 0 {
      break
    }
    parser.feed_chunk(buf[:n])
  }
  parser.end_input()
  parser.finish()
}
