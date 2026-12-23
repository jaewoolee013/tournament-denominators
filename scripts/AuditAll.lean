import JL01
/-!
Audit of every declaration of the package: `lake env lean scripts/AuditAll.lean`.
Fails if a `JL01` module declares an axiom or if any declaration depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`; also lists the modules that were loaded.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mine := mods.filter (fun m => m.getRoot == `JL01)
  logInfo m!"modules of the package ({mine.size}): {mine.toList}"
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut used : NameSet := {}
  let mut declared : List Name := []
  let mut bad : List (Name × List Name) := []
  let mut opaques : List Name := []
  let mut unsafes : List Name := []
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless (mods[idx.toNat]!).getRoot == `JL01 do continue
    n := n + 1
    match info with
    | .axiomInfo _ => declared := c :: declared
    | .thmInfo _ => thms := thms + 1
    | .opaqueInfo _ => opaques := c :: opaques
    | _ => pure ()
    if info.isUnsafe || info.isPartial then unsafes := c :: unsafes
    let ax ← liftCoreM (collectAxioms c)
    for a in ax do used := used.insert a
    let b := ax.toList.filter (fun a => !ok.contains a)
    unless b.isEmpty do bad := (c, b) :: bad
  logInfo m!"declarations: {n}, theorems: {thms}, axioms used: {used.toList}"
  logInfo m!"axioms declared in the package: {declared}; opaque: {opaques}; unsafe or partial: {unsafes}"
  unless declared.isEmpty && bad.isEmpty do throwError "AUDIT FAILED {bad}"
  logInfo "AUDIT OK"
