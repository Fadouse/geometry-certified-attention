module

import CertifiedAttention
import Lean.Util.CollectAxioms

/-!
# Audit the compiled project

Check all project modules and declarations, including generated proofs and
definitions. Lean generates unsafe implementation helpers for inductives.
These cannot appear in safe proofs.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  for entry in ← System.FilePath.readDir "CertifiedAttention" do
    if entry.path.extension != some "lean" || entry.fileName == "AxiomCheck.lean" then continue
    let some stem := entry.path.fileStem | throwError "Invalid module file"
    let name := Name.str `CertifiedAttention stem
    unless env.header.moduleNames.contains name do
      throwError "{name} is missing from the library"
    modules := modules + 1
  let mut checked : Nat := 0
  let mut axiomFree : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if !(`CertifiedAttention).isPrefixOf name then continue
    for decl in data.constants do
      let n := decl.name
      if decl.isUnsafe && !n.isInternal then throwError "Unsafe declaration {n}"
      let axioms ← collectAxioms n
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} uses unexpected axiom {a}"
      checked := checked + 1
      if axioms.isEmpty then axiomFree := axiomFree + 1
  if modules == 0 || checked == 0 then throwError "No project declarations found"
  logInfo m!"Lean audited {checked} declarations in {modules} modules, {axiomFree} axiom-free."
