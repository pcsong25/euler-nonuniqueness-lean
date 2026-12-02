import EulerLean.Euler.Definition11Distribution
import EulerLean.Euler.Theorem12Actual
import EulerLean.Patch.Proposition46
import Lean.Util.CollectAxioms

/-! Release audit of the exact theorem, the distributional equivalence
and the completed finite-step continuation. This command only inspects
declarations already checked by the Lean kernel. -/

#check (EulerLean.Euler.theorem12 : EulerLean.Euler.Theorem12Target)
#print axioms EulerLean.Euler.theorem12
#print axioms EulerLean.Euler.definition11_iff_distribution_momentum
#print axioms EulerLean.Patch.proposition_4_6
#print axioms EulerLean.Patch.Proposition46.realize

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[``EulerLean.Euler.theorem12, ``EulerLean.Euler.definition11_iff_distribution_momentum,
    ``EulerLean.Patch.proposition_4_6, ``EulerLean.Patch.Proposition46.realize]
  for root in roots do
    let mut pending := #[root]
    let mut visited : Std.HashSet Name := {root}
    let mut modules : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    let mut opaqueBodies : Nat := 0
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      let some info := env.checked.get.find? name | throwError "Missing checked declaration {name}"
      let some index := env.getModuleIdxFor? name | throwError "Missing module for {name}"
      modules := modules.insert env.header.moduleNames[index.toNat]!
      if info.isUnsafe || info.isPartial then throwError "Unsafe or partial dependency {name}"
      let body := info.value? true
      if info.type.hasMVar || info.type.hasFVar || body.any (fun v => v.hasMVar || v.hasFVar) then
        throwError "Open type or value at {name}"
      let mut children := info.type.getUsedConstants
      if let some value := body then children := children ++ value.getUsedConstants
      match info with
      | .axiomInfo _ =>
        unless allowed.contains name do throwError "Unapproved axiom {name}"
        axioms := axioms.push name
      | .opaqueInfo _ =>
        unless body.isSome do throwError "Missing opaque body {name}"
        opaqueBodies := opaqueBodies + 1
      | .inductInfo value => children := children ++ value.ctors.toArray
      | .recInfo value =>
        for rule in value.rules do children := children.push rule.ctor ++ rule.rhs.getUsedConstants
      | _ => pure ()
      for child in children do
        unless visited.contains child do
          visited := visited.insert child
          pending := pending.push child
    unless axioms.qsort Name.lt == (← collectAxioms root).qsort Name.lt do
      throwError "Transitive body traversal disagrees with the compiler for {root}"
    logInfo m!"{root}: {visited.size} checked declarations, {modules.size} modules, {opaqueBodies} opaque bodies, axioms {axioms.qsort Name.lt}"
