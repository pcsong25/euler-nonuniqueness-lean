import EulerLean.Patch.PointEnergyVelocity
import EulerLean.Patch.SpaceTimeScalarTransport
import EulerLean.Patch.NeutralLogPotentialDecay

/-!
# Actual point-energy absolute continuity and FTC

The center paths are genuinely AC, with one positive separation before all
physical times. The logarithm is Lipschitz on the actual nonconvex exterior
set by the positive-radius scalar log estimate and the norm inequality.
One finite compact spacetime tube contains all center paths; actual global
joint-C1 regularity gives the stream's Lipschitz bound there. Actual center
derivatives exist on one common conull time set by finite-dimensional BV
calculus. No point-energy AC or material energy equation is assumed.
Local-only streams need a separate extension/jet-agreement argument.
-/

noncomputable section

namespace EulerLean.Patch.PointEnergyTransport

open Set Filter MeasureTheory Euler AdaptedRadius TransportMoment PointEnergyDerivative PointEnergyVelocity
open scoped Topology NNReal

def rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  velocityRate ε b (fun i => deriv (b i) t) P t

/-- The exterior set need not be convex: scalar radii and the norm
inequality prove the actual logarithm's Lipschitz estimate. -/
theorem lipschitzOn_G0 {ell : ℝ} (hell : 0 < ell) :
    LipschitzOnWith ⟨ell⁻¹, (inv_pos.mpr hell).le⟩ G0 {z : Plane | ell ≤ ‖z‖} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change |Real.log ‖x‖ - Real.log ‖y‖| ≤ ell⁻¹ * dist x y
  exact (NeutralLogPotentialDecay.abs_log_sub_le hell hx hy).trans
    (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y)
      (inv_nonneg.mpr hell.le))

theorem ac_finset_sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) 0 1) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, f i t) 0 1 := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  | @insert i S hi ih =>
      intro hf
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- One genuine finite bound is chosen before every center and time. -/
theorem exists_common_center_bound {ι : Type*} [Fintype ι] {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1) :
    ∃ B ≥ 0, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖b i t‖ ≤ B := by
  have hex (i : ι) : ∃ B ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖b i t‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (by simpa only [uIcc_of_le zero_le_one] using (hb i).continuousOn)
    exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB t ht).trans (le_max_right _ _)⟩
  choose B hB hbound using hex
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), fun i t ht => (hbound i t ht).trans ?_⟩
  exact Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)

theorem pointEnergy_ac {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 1 := by
  have hlog (i j : ι) (hij : i < j) :
      AbsolutelyContinuousOnInterval (fun t => ε i * ε j * G0 (b i t - b j t)) 0 1 := by
    apply (RadialMomentRate.ac_comp_lipschitzOn ((hb i).sub (hb j)) (lipschitzOn_G0 hell) ?_).const_mul
    intro t ht
    exact hsep t (by simpa only [uIcc_of_le zero_le_one] using ht) i j hij.ne
  have hG := ac_finset_sum Finset.univ (fun i t =>
    ∑ j ∈ Finset.univ.filter (fun j => i < j), ε i * ε j * G0 (b i t - b j t))
    (fun i _ => ac_finset_sum _ _ (fun j hj => hlog i j (Finset.mem_filter.mp hj).2))
  obtain ⟨B, _, hbound⟩ := exists_common_center_bound hb
  obtain ⟨_, _, _, K, hLip⟩ := SpaceTimeScalarTransport.exists_scalar_bounds hP (max 1 B)
  have hstream (i : ι) : AbsolutelyContinuousOnInterval (fun t => ε i * P (t, b i t)) 0 1 := by
    have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    apply (RadialMomentRate.ac_comp_lipschitzOn
      (absolutelyContinuousOnInterval_prodMk hid (hb i)) hLip ?_).const_mul
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    exact SpaceTimeScalarTransport.mem_coarse_tube ht'
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound i t ht')
  exact hG.neg.sub (ac_finset_sum Finset.univ _ (fun i _ => hstream i))

/-- Genuine finite-dimensional BV differentiability gives the actual
derivatives of all center paths on one common conull set of times. -/
theorem ae_hasDerivAt_centers {ι : Type*} [Fintype ι] {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      ∀ i, HasDerivAt (b i) (deriv (b i) t) t := by
  have hd (i : ι) := (hb i).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [(ae_all_iff.mpr hd).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with t ht htmem
  intro i
  exact (ht i (by simpa only [uIcc_of_le zero_le_one] using Ioo_subset_Icc_self htmem)).hasDerivAt

theorem ae_hasDerivAt_pointEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (pointEnergy ε b P) (rate ε b P t) t := by
  filter_upwards [ae_hasDerivAt_centers hb, ae_restrict_mem measurableSet_Ioo] with t ht htmem
  apply hasDerivAt_pointEnergy_velocityRate ε ht
  · intro i j hij
    exact sub_ne_zero.mp (norm_pos_iff.mp (hell.trans_le (hsep t (Ioo_subset_Icc_self htmem) i j hij)))
  · intro i
    exact hP.differentiable (by norm_num) _

/-- Actual AC, integrable physical point-velocity rate, a.e. derivative,
and every-time FTC. No point-energy regularity is an input. -/
theorem pointEnergy_transport {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 1 ∧
      Integrable (rate ε b P) timeMeasure ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (pointEnergy ε b P) (rate ε b P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (rate ε b P) volume 0 t ∧
        pointEnergy ε b P t = pointEnergy ε b P 0 + ∫ s in 0..t, rate ε b P s := by
  have hac := pointEnergy_ac ε hb hell hsep hP
  have hd := ae_hasDerivAt_pointEnergy ε hb hell hsep hP
  have he : deriv (pointEnergy ε b P) =ᵐ[timeMeasure] rate ε b P := by
    have hh := hd.mono fun t ht => ht.deriv
    have htime : (volume : Measure ℝ).restrict (Ioo 0 1) = timeMeasure :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hh
  have hi : Integrable (rate ε b P) timeMeasure :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hac.intervalIntegrable_deriv).congr he
  refine ⟨hac, hi, hd, fun t ht => ?_⟩
  have hμ : (volume : Measure ℝ).restrict (Icc 0 t) ≤ timeMeasure :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le zero_le_one] using Icc_subset_Icc le_rfl ht.2
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_measure hμ), ?_⟩
  have hFTC : (∫ s in 0..t, rate ε b P s) = pointEnergy ε b P t - pointEnergy ε b P 0 := by
    calc
      _ = ∫ s in 0..t, deriv (pointEnergy ε b P) s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := (hac.mono hsub).integral_deriv_eq_sub
  linarith

end EulerLean.Patch.PointEnergyTransport
