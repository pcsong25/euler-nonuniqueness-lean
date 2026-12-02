import EulerLean.Patch.IntervalScalarTransport
import EulerLean.Patch.PointEnergyTransport
import EulerLean.Patch.LocalPointEnergyTransport
import EulerLean.Patch.SupportedExteriorEnergyCancellation

/-!
# Genuine moving point energy on a positive finite source interval

Only actual AC noncolliding center paths and actual joint C1 scalar data
are used. Time normalization proves AC; original-time center derivatives
and the true finite-pair chain rule prove the original physical rate.
Neither a point ODE nor the desired energy equation is a hypothesis.
-/

noncomputable section
namespace EulerLean.Patch.IntervalPointEnergyTransport

open Set Filter MeasureTheory Euler TransportMoment PointEnergyDerivative PointEnergyVelocity
open scoped Topology

theorem pointEnergy_ac {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 < T) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 T := by
  let bn : ι → ℝ → Plane := fun i t => b i (T * t)
  let Pn := IntervalScalarTransport.normalizedScalar T P
  have hbn (i : ι) : AbsolutelyContinuousOnInterval (bn i) 0 1 :=
    ACTimeScaling.normalize (f := b i) hT (hb i)
  have hsepN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i j : ι) (hij : i ≠ j) :
      ell ≤ ‖bn i t - bn j t‖ := hsep _ (Flow.normalizedTime hT ⟨t, ht⟩).property i j hij
  have hn := PointEnergyTransport.pointEnergy_ac ε hbn hell hsepN
    (IntervalScalarTransport.contDiff_normalizedScalar hP T)
  have hn' : AbsolutelyContinuousOnInterval (pointEnergy ε bn Pn) (T⁻¹ * 0) (T⁻¹ * T) := by
    simpa only [mul_zero, inv_mul_cancel₀ hT.ne'] using hn
  have ho := ACTimeScaling.precomp_positive_mul (inv_pos.mpr hT) hn'
  have heq : (fun s => pointEnergy ε bn Pn (T⁻¹ * s)) = pointEnergy ε b P := by
    funext s
    have hc : T * (T⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    simp only [pointEnergy, bn, Pn, IntervalScalarTransport.normalizedScalar, hc]
  rwa [heq] at ho

/-- Every actual center derivative exists on one common conull set of
original times. The endpoints are correctly excluded from the ODE claim. -/
theorem ae_hasDerivAt_centers {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    {b : ι → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ∀ i, HasDerivAt (b i) (deriv (b i) t) t := by
  have hd (i : ι) := (hb i).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [(ae_all_iff.mpr hd).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with t ht htmem
  intro i
  exact (ht i (by simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self htmem)).hasDerivAt

theorem pointEnergy_transport {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 < T) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 T ∧
      Integrable (PointEnergyTransport.rate ε b P) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (pointEnergy ε b P) (PointEnergyTransport.rate ε b P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        pointEnergy ε b P t = pointEnergy ε b P 0 + ∫ s in 0..t, PointEnergyTransport.rate ε b P s := by
  have hac := pointEnergy_ac hT ε hb hell hsep hP
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (pointEnergy ε b P) (PointEnergyTransport.rate ε b P t) t := by
    filter_upwards [ae_hasDerivAt_centers hT.le hb, ae_restrict_mem measurableSet_Ioo] with t ht htm
    apply hasDerivAt_pointEnergy_velocityRate ε ht
    · intro i j hij
      exact sub_ne_zero.mp (norm_pos_iff.mp
        (hell.trans_le (hsep t (Ioo_subset_Icc_self htm) i j hij)))
    · exact fun i => hP.differentiable (by norm_num) _
  have he : deriv (pointEnergy ε b P) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      PointEnergyTransport.rate ε b P := by
    have hh := hd.mono fun _ ht => ht.deriv
    have htime : (volume : Measure ℝ).restrict (Ioo 0 T) = (volume : Measure ℝ).restrict (Icc 0 T) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rwa [htime] at hh
  have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hac.intervalIntegrable_deriv).congr he
  refine ⟨hac, hi, hd, fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hT.le] using Icc_subset_Icc le_rfl ht.2
  have hFTC : (∫ s in 0..t, PointEnergyTransport.rate ε b P s) =
      pointEnergy ε b P t - pointEnergy ε b P 0 := by
    calc
      _ = ∫ s in 0..t, deriv (pointEnergy ε b P) s := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
      _ = _ := (hac.mono hsub).integral_deriv_eq_sub
  linarith

/-- The ORIGINAL local scalar has the same true finite-interval point
energy law, through a genuine compact extension and actual full-jet
agreement. No global regularity of the source scalar is added. -/
theorem pointEnergy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 < T) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, b i t) ∈ K) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 T ∧
      Integrable (PointEnergyTransport.rate ε b P) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (pointEnergy ε b P) (PointEnergyTransport.rate ε b P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        pointEnergy ε b P t = pointEnergy ε b P 0 + ∫ s in 0..t, PointEnergyTransport.rate ε b P s := by
  obtain ⟨Pe, N, hPe, _, _, hN, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  have hn := pointEnergy_transport hT ε hb hell hsep hPe
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : pointEnergy ε b Pe t = pointEnergy ε b P t :=
    LocalPointEnergyTransport.pointEnergy_eq_of_values ε b (fun i => heq (hKN (hCenters t ht i)))
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      PointEnergyTransport.rate ε b Pe t = PointEnergyTransport.rate ε b P t :=
    LocalPointEnergyTransport.velocityRate_eq_of_jets ε b (fun i => deriv (b i) t)
      (fun i => hjet (hKN (hCenters t ht i)))
      (fun i => SupportedExteriorEnergyCancellation.gradient_slice_eq_of_eqOn hN heq
        (hKN (hCenters t ht i)))
  have hrAE : PointEnergyTransport.rate ε b Pe =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      PointEnergyTransport.rate ε b P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrate t ht
  have hi := hn.2.1.congr hrAE
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      pointEnergy ε b P t = pointEnergy ε b P 0 + ∫ s in 0..t, PointEnergyTransport.rate ε b P s := by
    rw [← hval t ht, hn.2.2.2 t ht, hval 0 ⟨le_rfl, hT.le⟩]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  obtain ⟨hac, hd⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hi hFTC
  exact ⟨hac, hi, hd, hFTC⟩

end EulerLean.Patch.IntervalPointEnergyTransport
