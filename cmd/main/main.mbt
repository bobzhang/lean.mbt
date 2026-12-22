// `lean-check [--silent] [--verbose] [--parse-only] [--time] FILE`: replay
// every declaration of a Lean NDJSON export through the MoonBit kernel (like
// Lean's `leanchecker --from-export FILE`). Exit code 0 when all are accepted.

///|
fn main {
  let all_args = @env.args()
  // Under node the list starts with the interpreter and the script.
  let skip = if all_args.length() > 1 &&
    (
      all_args[1].has_suffix(".js") ||
      all_args[1].has_suffix(".cjs") ||
      all_args[1].has_suffix(".mjs")
    ) {
    2
  } else {
    1
  }
  let args = all_args[@cmp.minimum(skip, all_args.length()):]
  let flags = args.iter().filter(a => a.has_prefix("-")).to_array()
  let files = args.iter().filter(a => !a.has_prefix("-")).to_array()
  let silent = flags.contains("--silent")
  let verbose = flags.contains("--verbose")
  let parse_only = flags.contains("--parse-only")
  let time = flags.contains("--time")
  let say = (msg : String) => if !silent { println(msg) }
  guard files is [file] else {
    say(
      "usage: lean-check [--silent] [--verbose] [--parse-only] [--time] FILE.ndjson",
    )
    @env.exit(2)
  }
  let started = @env.now()
  let exported = read_export(file) catch {
    ReadError(msg) => {
      say("cannot read \{file}: \{msg}")
      @env.exit(2)
    }
    e => {
      say("malformed export: \{e}")
      @env.exit(2)
    }
  }
  let loaded = @env.now()
  if time {
    say("read and parsed in \{loaded - started} ms")
  }
  if parse_only {
    say("parsed \{exported.order.length()} constants")
    return
  }
  let mut count = 0
  let mut last = @env.now()
  let on_added = (n : @kernel.Name) => {
    count += 1
    if verbose {
      let t = @env.now()
      say("ok \{n} (\{t - last} ms)")
      last = t
    }
  }
  let _ = @export.replay(exported, on_added~) catch {
    e => {
      say("MoonBit kernel rejects the export: \{e}")
      @env.exit(1)
    }
  }
  if time {
    say("checked in \{@env.now() - loaded} ms")
  }
  let version = exported.format_version.unwrap_or("unknown")
  say(
    "MoonBit kernel accepts the export (format \{version}): \{exported.order.length()} constants, \{count} declarations checked",
  )
}

///|
priv suberror ReadError {
  ReadError(String)
}
