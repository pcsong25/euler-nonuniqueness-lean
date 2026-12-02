import EulerLean.Patch.OffSourceGradientOperatorTransport

/-!
# Finite sums of genuine operator transport laws

The source assembly uses all four rows at every other finite index.
This elementary finite calculus step keeps rate integrability before
FTC, and intersects only finitely many genuine derivative conull sets.
It neither prescribes a PDE law nor assumes a derivative for a sum.
-/

noncomputable section
namespace EulerLean.Patch.FiniteOperatorTransport
open Set Filter MeasureTheory Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ac_sum {ι : Type*} (s : Finset ι) {T : ℝ}
    (G : ι → ℝ → E)
    (hG : ∀ i ∈ s, AbsolutelyContinuousOnInterval (G i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, G i t) 0 T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : E))).contDiffOn.absolutelyContinuousOnInterval
  | @insert i s his ih =>
    have hi := hG i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => hG j (Finset.mem_insert_of_mem hj))
    convert! hi.add hs using 1
    funext t
    simp only [Finset.sum_insert his, Pi.add_apply]

theorem sum_laws {ι : Type*} (s : Finset ι) {T : ℝ} (hT : 0 ≤ T)
    (G R : ι → ℝ → E)
    (hI : ∀ i ∈ s, Integrable (R i) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hAC : ∀ i ∈ s, AbsolutelyContinuousOnInterval (G i) 0 T)
    (hD : ∀ i ∈ s, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      HasDerivAt (G i) (R i t) t)
    (hFTC : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) T,
      G i t = G i 0 + ∫ r in 0..t, R i r) :
    Integrable (fun t => ∑ i ∈ s, R i t) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, G i t) 0 T ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        HasDerivAt (fun r => ∑ i ∈ s, G i r) (∑ i ∈ s, R i t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i ∈ s, G i t) = (∑ i ∈ s, G i 0) + ∫ r in 0..t, ∑ i ∈ s, R i r := by
  have hRI : Integrable (fun t => ∑ i ∈ s, R i t) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    integrable_finsetSum s (fun i hi => hI i hi)
  refine ⟨hRI, ac_sum s G hAC, ?_, ?_⟩
  · filter_upwards [(eventually_all_finset s).mpr hD] with t ht
    exact HasDerivAt.fun_sum ht
  · intro t ht
    have hIt (i : ι) (hi : i ∈ s) : IntervalIntegrable (R i) volume 0 t := by
      have hfull : IntervalIntegrable (R i) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hI i hi)
      apply hfull.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    rw [intervalIntegral.integral_finsetSum hIt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => hFTC i hi t ht)

end EulerLean.Patch.FiniteOperatorTransport
