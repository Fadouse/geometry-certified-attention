import Lean

/-! Optional independent rechecking of the compiled library and its proof dependencies. -/
open Lean

def proofNames : IO (Array String) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CertifiedAttention}] {}
  let mut roots := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if !(`CertifiedAttention).isPrefixOf name then continue
    for decl in data.constants do
      if decl.isTheorem && !decl.name.isInternal then
        roots := roots.push decl.name.toString
  if roots.isEmpty then throw <| IO.userError "No proofs to export"
  return roots

def main : IO Unit := do
  let roots ← proofNames
  IO.println s!"Exporting {roots.size} theorems, including generated ones"
  IO.FS.withTempFile fun out path ↦ do
    let child ← IO.Process.spawn {
      cmd := "leanexport"
      args := #["CertifiedAttention", "--"] ++ roots
      stdout := .piped }
    repeat
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then break
      out.write chunk
    out.flush
    if (← child.wait) != 0 then throw <| IO.userError "Proof export failed"
    IO.FS.withTempFile fun cfg file ↦ do
      cfg.putStr (Json.mkObj [
        ("export_file_path", toJson path.toString),
        ("permitted_axioms", toJson ["propext", "Classical.choice", "Quot.sound"]),
        ("unpermitted_axiom_hard_error", toJson true),
        ("nat_extension", toJson true), ("string_extension", toJson true),
        ("num_threads", toJson 2), ("stack_size_bytes", toJson 67108864),
        ("pp_to_stdout", toJson true), ("print_axioms", toJson true),
        ("print_success_message", toJson true)]).compress
      cfg.flush
      IO.print (← IO.Process.run {cmd := "nanoda_bin", args := #[file.toString]})
    IO.print (← IO.Process.run {
      cmd := "leanchecker-paranoid"
      args := #["--from-export", path.toString]})
