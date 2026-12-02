import EulerLean.Euler.Theorem12Actual
import Lean.Util.CollectAxioms

/-! Audit-only traversal of the checked environment. The file is separate
from the production theorem. Each row identifies the defining module,
declaration kind and fully qualified name of a transitive dependency. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := ``EulerLean.Euler.theorem12
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := #[root]
  let mut seen : Std.HashSet Name := {root}
  let mut rows : Array String := #[]
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    let some ci := env.checked.get.find? name | throwError "Missing checked declaration {name}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {name}"
    let mut children := ci.type.getUsedConstants
    if ci.type.hasMVar || ci.type.hasFVar then throwError "Open type {name}"
    if let some value := ci.value? true then
      if value.hasMVar || value.hasFVar then throwError "Open body {name}"
      children := children ++ value.getUsedConstants
    let kind ← match ci with
      | .axiomInfo _ => do
        if !allowed.contains name then throwError "Unapproved axiom {name}"
        axioms := axioms.push name
        pure "axiom"
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .opaqueInfo _ => pure "opaque-with-value"
      | .quotInfo _ => pure "quotient"
      | .ctorInfo _ => pure "constructor"
      | .inductInfo v => do
        children := children ++ v.ctors.toArray
        pure "inductive"
      | .recInfo v => do
        for rule in v.rules do
          children := children ++ rule.rhs.getUsedConstants
        pure "recursor"
    let idx ← match env.getModuleIdxFor? name with
      | some idx => pure idx
      | none => throwError "Missing module of {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    rows := rows.push (mod.toString ++ "\t" ++ kind ++ "\t" ++ name.toString)
    for child in children do
      if !seen.contains child then
        seen := seen.insert child
        pending := pending.push child
  let builtinAxioms ← Lean.collectAxioms root
  if axioms.qsort Name.lt != builtinAxioms.qsort Name.lt then
    throwError "Body traversal and the compiler axiom inventory disagree"
  let path ← IO.getEnv "EULER_THEOREM_CLOSURE"
  if let some outfile := path then
    IO.FS.writeFile outfile ("module\tkind\tdeclaration\n" ++ String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
  logInfo m!"EXACT_THEOREM {root} checked_declarations={rows.size} axioms={axioms.qsort Name.lt}"
