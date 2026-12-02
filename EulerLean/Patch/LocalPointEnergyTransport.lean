import EulerLean.Patch.PointEnergyTransport
import EulerLean.Patch.CompactScalarExtension

/-!
# Genuine point-energy transport for the original local scalar

An actual local joint-C1 scalar on an open neighborhood of ONE compact
tube containing all actual center paths is sufficient. The proved cutoff
constructs a global C1 representative; actual value/full-jet agreement
preserves the point Hamiltonian, point velocities and physical velocity
rate. Actual global FTC then transfers to the ORIGINAL scalar, followed
by genuine AC/a.e.-derivative reconstruction. No stream-field, desired
point-energy derivative, or global regularity assumption is added.
-/

noncomputable section
namespace EulerLean.Patch.LocalPointEnergyTransport

open Set Filter MeasureTheory Euler AdaptedRadius TransportMoment
open PointEnergyDerivative PointEnergyVelocity PointEnergyTransport
open scoped Topology

/-- One ACTUAL global extension preserves every center value, full joint
first jet, and spatial gradient at EVERY physical time. -/
theorem exists_center_extension {ι : Type*} {b : ι → ℝ → Plane}
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (t, b i t) ∈ K) :
    ∃ Pe : ℝ × Plane → ℝ, ContDiff ℝ 1 Pe ∧ HasCompactSupport Pe ∧ tsupport Pe ⊆ S ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
        Pe (t, b i t) = P (t, b i t) ∧ fderiv ℝ Pe (t, b i t) = fderiv ℝ P (t, b i t) ∧
        gradient (fun x : Plane => Pe (t, x)) (b i t) = gradient (fun x : Plane => P (t, x)) (b i t) := by
  obtain ⟨Pe, N, hPe, hc, hPeS, hN, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  refine ⟨Pe, hPe, hc, hPeS, ?_⟩
  intro t ht i
  have hp : (t, b i t) ∈ N := hKN (hTube t ht i)
  refine ⟨heq hp, hjet hp, ?_⟩
  have he : Pe =ᶠ[𝓝 (t, b i t)] P := by
    filter_upwards [hN.mem_nhds hp] with q hq
    exact heq hq
  have hparam : Continuous (fun x : Plane => (t, x)) := continuous_const.prodMk continuous_id
  exact (he.comp_tendsto (hparam.tendsto (b i t))).gradient_eq

/-- Actual equality of the source point energies follows from the SAME
scalar values, with the finite point interaction unchanged. -/
theorem pointEnergy_eq_of_values {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) {P Q : ℝ × Plane → ℝ} {t : ℝ}
    (heq : ∀ i, Q (t, b i t) = P (t, b i t)) : pointEnergy ε b Q t = pointEnergy ε b P t := by
  have hs : (∑ i, ε i * Q (t, b i t)) = ∑ i, ε i * P (t, b i t) :=
    Finset.sum_congr rfl (fun i _ => by rw [heq i])
  simp only [pointEnergy, hs]

/-- The actual point velocity is preserved by genuine spatial-gradient agreement. -/
theorem pointVelocity_eq_of_gradients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) {P Q : ℝ × Plane → ℝ} {t : ℝ}
    (hgrad : ∀ i, gradient (fun x : Plane => Q (t, x)) (b i t) =
      gradient (fun x : Plane => P (t, x)) (b i t)) (i : ι) :
    pointVelocity ε b Q t i = pointVelocity ε b P t i := by
  unfold pointVelocity
  rw [hgrad i]

/-- Full-jet and spatial-gradient agreement preserve the literal physical
point-velocity rate for any actual center-velocity vector. -/
theorem velocityRate_eq_of_jets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (db : ι → Plane) {P Q : ℝ × Plane → ℝ} {t : ℝ}
    (hjet : ∀ i, fderiv ℝ Q (t, b i t) = fderiv ℝ P (t, b i t))
    (hgrad : ∀ i, gradient (fun x : Plane => Q (t, x)) (b i t) =
      gradient (fun x : Plane => P (t, x)) (b i t)) :
    velocityRate ε b db Q t = velocityRate ε b db P t := by
  unfold velocityRate
  simp_rw [pointVelocity_eq_of_gradients ε b hgrad, hjet]

/-- The local-source point-energy AC, rate integrability, actual derivative
and every-time FTC, with original P and actual center derivatives throughout. -/
theorem pointEnergy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 1)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (t, b i t) ∈ K) :
    AbsolutelyContinuousOnInterval (pointEnergy ε b P) 0 1 ∧
      Integrable (rate ε b P) timeMeasure ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (pointEnergy ε b P) (rate ε b P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (rate ε b P) volume 0 t ∧
        pointEnergy ε b P t = pointEnergy ε b P 0 + ∫ s in 0..t, rate ε b P s := by
  obtain ⟨Pe, hPe, _, _, hjets⟩ := exists_center_extension hK hS hKS hP hTube
  obtain ⟨_, hiPe, _, hallPe⟩ := PointEnergyTransport.pointEnergy_transport ε hb hell hsep hPe
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pointEnergy ε b Pe t = pointEnergy ε b P t :=
    pointEnergy_eq_of_values ε b (fun i => (hjets t ht i).1)
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : rate ε b Pe t = rate ε b P t :=
    velocityRate_eq_of_jets ε b (fun i => deriv (b i) t)
      (fun i => (hjets t ht i).2.1) (fun i => (hjets t ht i).2.2)
  have hrAE : rate ε b Pe =ᵐ[timeMeasure] rate ε b P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrate t ht
  have hi : Integrable (rate ε b P) timeMeasure := hiPe.congr hrAE
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ s in 0..t, rate ε b Pe s) =
      ∫ s in 0..t, rate ε b P s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pointEnergy ε b P t =
      pointEnergy ε b P 0 + ∫ s in 0..t, rate ε b P s := by
    rw [← hval t ht, (hallPe t ht).2, hval 0 (by simp), hprim t ht]
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hi heq
  refine ⟨hac, hi, hd, fun t ht => ⟨?_, heq t ht⟩⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))

end EulerLean.Patch.LocalPointEnergyTransport
