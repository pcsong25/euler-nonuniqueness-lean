import EulerLean.Foundation.CurrentWeightedDifferenceIntegral

/-!
# Entrance, reference and current weighted difference cost

Frozen source PDF pp.34--35,(4.8)--(4.9). The ORIGINAL weight remains
exp(-integral0s a). Genuine a L1 and the CURRENT after-entrance weighted
bounds supply the terminal exponential cost, without a reset or future
crossing. Actual Delta and reference Q continuity, and the literal
U=Q+Delta on the closed interval, prove U and absolute-U integrability
BEFORE integral comparison and the exact adjacent-interval split.
No positive lower bound is imposed before entrance. Preactivation and
producing the actual Section5 weighted hypotheses remain separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.EntranceReferenceIntegralBound
open Set Filter MeasureTheory
open scoped Topology

/-- The exact entrance/reference allowance from CURRENT provisional data. -/
theorem bound {a Δ Q U : ℝ → ℝ} {ent S lambda cw CW ε hStar b : ℝ}
    (hEnt : 0 ≤ ent) (hEnd : ent ≤ S) (hlambda : 0 < lambda)
    (hcw : 0 < cw) (hCW : 0 < CW) (hε : 0 < ε)
    (hA : Integrable a ((volume : Measure ℝ).restrict (Icc 0 S)))
    (hLower : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo ent S)), lambda/2 ≤ a t)
    (hΔ : ContinuousOn Δ (Icc 0 S)) (hQ : ContinuousOn Q (Icc 0 S))
    (hEntrance : ∀ t ∈ Icc (0 : ℝ) ent, |Δ t| ≤ 2*hStar)
    (hWeighted : ∀ t ∈ Icc ent S,
      (cw/2)*ε ≤ CurrentWeightedDifferenceIntegral.weight a t*Δ t ∧
      CurrentWeightedDifferenceIntegral.weight a t*Δ t ≤ 2*CW*ε)
    (hTerminal : Δ S ≤ hStar)
    (hReference : ∀ t ∈ Icc (0 : ℝ) S, |Q t| ≤ b)
    (hU : ∀ t ∈ Icc (0 : ℝ) S, U t=Q t+Δ t) :
    ContinuousOn U (Icc (0 : ℝ) S) ∧
      Integrable U ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun t => |U t|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∫ t in 0..S, |U t|) ≤ b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2)) := by
  have hS : 0 ≤ S := hEnt.trans hEnd
  have hAfter := CurrentWeightedDifferenceIntegral.bounds hEnt hEnd hlambda hcw hCW hε hA hLower
    (hΔ.mono (Icc_subset_Icc hEnt le_rfl)) hWeighted hTerminal
  have hUC : ContinuousOn U (Icc (0 : ℝ) S) := (hQ.add hΔ).congr hU
  have hUI : Integrable U ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    hUC.integrableOn_compact isCompact_Icc
  have hAbsUI : Integrable (fun t => |U t|) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    hUC.abs.integrableOn_compact isCompact_Icc
  have hΔI : IntervalIntegrable (fun t => |Δ t|) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (hΔ.abs.integrableOn_compact isCompact_Icc)
  have hQI : IntervalIntegrable (fun t => |Q t|) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (hQ.abs.integrableOn_compact isCompact_Icc)
  have hBeforeI : IntervalIntegrable (fun t => |Δ t|) volume 0 ent := hΔI.mono_set (by
    rw [uIcc_of_le hEnt,uIcc_of_le hS]
    exact Icc_subset_Icc le_rfl hEnd)
  have hAfterI : IntervalIntegrable (fun t => |Δ t|) volume ent S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hEnd).mpr hAfter.2.2.2.1
  have hBefore : (∫ t in 0..ent, |Δ t|) ≤ 2*hStar*ent := by
    have hh := intervalIntegral.integral_mono_on hEnt hBeforeI intervalIntegrable_const hEntrance
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  have hRef : (∫ t in 0..S, |Q t|) ≤ b*S := by
    have hh := intervalIntegral.integral_mono_on hS hQI intervalIntegrable_const hReference
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hBeforeI hAfterI
  have hCompare : (∫ t in 0..S, |U t|) ≤ (∫ t in 0..S, |Q t|)+(∫ t in 0..S, |Δ t|) := by
    have hh := intervalIntegral.integral_mono_on hS
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hAbsUI) (hQI.add hΔI)
      (fun t ht => by rw [hU t ht]; exact abs_add_le _ _)
    simpa only [intervalIntegral.integral_add hQI hΔI] using hh
  refine ⟨hUC,hUI,hAbsUI,?_⟩
  calc
    _ ≤ (∫ t in 0..S, |Q t|)+(∫ t in 0..S, |Δ t|) := hCompare
    _ = (∫ t in 0..S, |Q t|)+((∫ t in 0..ent, |Δ t|)+(∫ t in ent..S, |Δ t|)) := by rw [hSplit]
    _ ≤ b*S+(2*hStar*ent+4*CW*hStar/(cw*(lambda/2))) :=
      add_le_add hRef (add_le_add hBefore hAfter.2.2.2.2)
    _ = _ := by ring

end EulerLean.EntranceReferenceIntegralBound
