import EulerLean.Patch.CentroidDynamics
import EulerLean.Patch.SupportedExteriorEnergyCancellation
import EulerLean.Patch.PointEnergyTransport
import EulerLean.Patch.LocalPointEnergyTransport

/-!
# Actual finite-cluster corrected-energy transport

The finite signed cluster is transported by the SAME actual flow as all
its components. Actual scalar moments and moving point energy identify
the manuscript's literal Q and give its temporal AC/FTC law. The local
assembly needs C1 regularity only on an open neighborhood of one actual
compact tube containing the supports and centroids. The physical stream
relation is required only on support. Rigid-frame cancellation and the
quantitative concentration bound remain separate proofs.
No centroid or corrected-energy evolution equation is assumed.
-/

noncomputable section
namespace EulerLean.Patch.ClusterCorrectedTransport

open Set Filter MeasureTheory Euler TransportMoment ClusterEnergy
open scoped ENNReal Topology

def total {ι : Type*} [Fintype ι] (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (t : ℝ) : Plane → ℝ := vorticity ε (fun i => μ i t)

def centers {ι : Type*} (μ : ι → ℝ → Plane → ℝ) (i : ι) (t : ℝ) : Plane :=
  CorrectedEnergyStatic.center (μ i t)

def energy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  CorrectedEnergyStatic.correctedEnergy η ε (fun i => μ i t) (fun x => P (t, x))

def rawRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  ExteriorEnergyCancellation.partialTimeRate P (total ε μ) t -
    PointEnergyTransport.rate ε (centers μ) P t

theorem exactTransport_total {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {X : ℝ → Plane → Plane} (ht : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X) :
    Flow.ExactTransport (total ε μ) (vorticity ε μ₀) X := by
  intro t htphys
  filter_upwards [ae_all_iff.mpr (fun i => ht i t htphys)] with x hx
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => ε i * z) (hx i)

theorem hasCompactSupport_vorticity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ι → Plane → ℝ} (hc : ∀ i, HasCompactSupport (μ i)) :
    HasCompactSupport (vorticity ε μ) := by
  have h : HasCompactSupport (∑ i, (fun x : Plane => ε i * μ i x)) :=
    HasCompactSupport.finset_sum (fun i _ => (hc i).mul_left)
  have heq : vorticity ε μ = ∑ i, (fun x : Plane => ε i * μ i x) := by
    funext x
    simp only [vorticity, Finset.sum_apply]
  rw [heq]
  exact h

theorem aestronglyMeasurable_total {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ}
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume) :
    AEStronglyMeasurable (Function.uncurry (total ε μ)) WeakEquation.spacetimeVolume := by
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (hμ i).const_mul (ε i)

/-- Actual weighted integrabilities justify expansion of the cluster
moment before the source energy is compared to the point energy. -/
theorem moment_total_eq_sum {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) (f : Plane → ℝ)
    (hi : ∀ i, Integrable (fun x : Plane => μ i x * f x) volume) :
    (∫ x : Plane, vorticity ε μ x * f x) = ∑ i, ε i * ∫ x : Plane, μ i x * f x := by
  have heq (x : Plane) : vorticity ε μ x * f x = ∑ i, ε i * (μ i x * f x) := by
    simp only [vorticity, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (ε i))]
  simp only [integral_const_mul]

theorem energy_eq_difference {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : ℝ × Plane → ℝ) (t : ℝ)
    (hi : ∀ i, Integrable (fun x : Plane => μ i t x * P (t, x)) volume) :
    energy η ε μ P t = ExteriorEnergyCancellation.correctedEnergy P (total ε μ) t -
      PointEnergyDerivative.pointEnergy ε (centers μ) P t -
        (Fintype.card ι : ℝ) / 2 * LogEnergyIntegrability.selfEnergy (DiskDensity.density η) := by
  have hm := moment_total_eq_sum ε (fun i => μ i t) (fun x => P (t, x)) hi
  unfold energy CorrectedEnergyStatic.correctedEnergy ExteriorEnergyCancellation.correctedEnergy
    PointEnergyDerivative.pointEnergy CorrectedEnergyStatic.pointHamiltonian
    SpaceTimeScalarTransport.moment
  change _ = LogEnergyCancellation.kineticEnergy (total ε μ t) -
    (∫ x : Plane, vorticity ε (fun i => μ i t) x * P (t, x)) - _ - _
  rw [hm]
  unfold kineticEnergy LogEnergyCancellation.kineticEnergy total centers
  ring

/-- The actual source Q is AC and has an integrable physical rate, an
a.e. derivative and an every-time FTC identity. Component centroids are
proved AC from genuine transport before the point-energy theorem is used. -/
theorem energy_transport {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) =
        LogEnergyCancellation.exteriorField (total ε μ) u t x)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖) :
    Integrable (rawRate ε μ P) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy η ε μ P) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy η ε μ P) (rawRate ε μ P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, rawRate ε μ P s := by
  have htotal := exactTransport_total ε htransport
  have hk := SupportedExteriorEnergyCancellation.correctedEnergy_transport hP hflow htotal
    (memLp_vorticity ε μ₀ h1) (memLp_vorticity ε μ₀ hTop)
    (hasCompactSupport_vorticity ε hc) (neutral_of_unit_masses ε μ₀ h1 hmass hεsum)
    (aestronglyMeasurable_total ε hμ) hu hU hspeed hstream
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 1 :=
    (centroid_transport hflow (htransport i) (memLp_one_iff_integrable.mp (h1 i))
      (hc i) (hμ i) hu hU hspeed).2.1
  have hp := PointEnergyTransport.pointEnergy_transport ε hb hell hsep hP
  have hm (i : ι) := SpaceTimeScalarTransport.moment_transport hP hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := energy_eq_difference η ε μ P t
    (fun i => ((hm i).2.2.2.2.2 t ht).1)
  have hr : Integrable (rawRate ε μ P) timeMeasure := hk.2.1.sub hp.2.1
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ s in 0..t, rawRate ε μ P s) =
        (∫ s in 0..t, ExteriorEnergyCancellation.partialTimeRate P (total ε μ) s) -
          ∫ s in 0..t, PointEnergyTransport.rate ε (centers μ) P s := by
    have hle : (volume : Measure ℝ).restrict (Icc 0 t) ≤ timeMeasure :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk.2.1.mono_measure hle))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hp.2.1.mono_measure hle))
  have hk0 := ((hk.2.2.2.2) 0 (by simp)).2.2
  simp only [intervalIntegral.integral_same, add_zero] at hk0
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, rawRate ε μ P s := by
    rw [heq t ht, heq 0 (by simp), ((hk.2.2.2.2) t ht).2.2,
      (hp.2.2.2 t ht).2, hprim t ht, hk0]
    ring
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr hFTC
  exact ⟨hr, hac, hd, hFTC⟩

/-- A compact tube containing each actual component's essential support
also contains the essential support of their literal signed sum. -/
theorem support_tube_total {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {K : Set (ℝ × Plane)}
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      total ε μ t x ≠ 0 → (t, x) ∈ K := by
  intro t ht
  filter_upwards [ae_all_iff.mpr (fun i => hTube i t ht)] with x hx
  intro hn
  by_contra hout
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  have hz : μ i t x = 0 := by_contra fun h => hout (hx i h)
  change ε i * μ i t x = 0
  rw [hz, mul_zero]

/-- The actual local scalar is integrable against each transported
component at every physical time. A genuine extension proves the bound;
per-time support equality transfers the ORIGINAL weighted value. -/
theorem component_moments_integrable_local {ι : Type*}
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => μ i t x * P (t, x)) volume := by
  obtain ⟨Pe, N, hPe, _, _, _, hKN, _, heq, _⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  intro i t ht
  have hi := ((SpaceTimeScalarTransport.moment_transport hPe hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.2.2.2.2 t ht).1
  apply hi.congr
  filter_upwards [hTube i t ht] with x hx
  by_cases hz : μ i t x = 0
  · simp only [hz, zero_mul]
  · rw [heq (hKN (hx hz))]

/-- Absolute time-space integrability of the ORIGINAL local scalar's
weighted partial-time derivative. Actual joint density measurability
justifies the support transfer before any time-section splitting. -/
theorem component_time_integrable_local {ι : Type*}
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K) :
    ∀ i, Integrable (fun p : ℝ × Plane => μ i p.1 p.2 * fderiv ℝ P p (1, 0))
      (timeMeasure.prod (volume : Measure Plane)) := by
  obtain ⟨Pe, _, hPe, _, _, _, hKN, _, _, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  intro i
  have hi := (SpaceTimeScalarTransport.integrable_components hPe hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).1
  exact hi.congr (SupportedExteriorEnergyCancellation.weighted_fderiv_congr
    hK.measurableSet (hμ i) (hTube i) (hjet.mono hKN) (fun _ => (1, 0)))

/-- Full local-scalar assembly: the SAME compact tube contains the actual
component supports and actual centroids. A genuine scalar extension is
used only to prove the law; the returned Q, rate and FTC use ORIGINAL P.
The physical stream relation is needed only on nonzero total vorticity. -/
theorem energy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (htransport : ∀ i, Flow.ExactTransport (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {P : ℝ × Plane → ℝ} {K S : Set (ℝ × Plane)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContDiffOn ℝ 1 P S)
    (hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (t, centers μ i t) ∈ K)
    (hstream : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => P (t, y)) x) =
        LogEnergyCancellation.exteriorField (total ε μ) u t x)
    {ell : ℝ} (hell : 0 < ell)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖) :
    Integrable (rawRate ε μ P) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy η ε μ P) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy η ε μ P) (rawRate ε μ P t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, rawRate ε μ P s := by
  obtain ⟨Pe, N, hPe, _, _, hN, hKN, _, heq, hjet⟩ :=
    CompactScalarExtension.exists_spacetime_extension hK hS hKS hP
  have htotalTube := support_tube_total ε hTube
  have hstreamPe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane), total ε μ t x ≠ 0 →
      perp (gradient (fun y : Plane => Pe (t, y)) x) =
        LogEnergyCancellation.exteriorField (total ε μ) u t x := by
    intro t ht
    filter_upwards [htotalTube t ht, hstream t ht] with x hx hv
    intro hn
    rw [SupportedExteriorEnergyCancellation.gradient_slice_eq_of_eqOn hN heq (hKN (hx hn))]
    exact hv hn
  have hmain := energy_transport η ε μ μ₀ hflow htransport h1 hTop hmass hc hεsum
    hμ hu hU hspeed hPe hstreamPe hell hsep
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : energy η ε μ Pe t = energy η ε μ P t := by
    have hm (i : ι) : (∫ x : Plane, μ i t x * Pe (t, x)) = ∫ x : Plane, μ i t x * P (t, x) := by
      apply integral_congr_ae
      filter_upwards [hTube i t ht] with x hx
      by_cases hz : μ i t x = 0
      · simp only [hz, zero_mul]
      · rw [heq (hKN (hx hz))]
    unfold energy CorrectedEnergyStatic.correctedEnergy
    simp_rw [hm]
    congr 2
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℝ => ε i * z) (heq (hKN (hCenters t ht i)))
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : rawRate ε μ Pe t = rawRate ε μ P t := by
    have htime : ExteriorEnergyCancellation.partialTimeRate Pe (total ε μ) t =
        ExteriorEnergyCancellation.partialTimeRate P (total ε μ) t := by
      unfold ExteriorEnergyCancellation.partialTimeRate
      congr 1
      apply integral_congr_ae
      filter_upwards [htotalTube t ht] with x hx
      by_cases hz : total ε μ t x = 0
      · simp only [hz, zero_mul]
      · simp only [SpaceTimeScalarTransport.timeDerivative, hjet (hKN (hx hz))]
    have hp : PointEnergyTransport.rate ε (centers μ) Pe t =
        PointEnergyTransport.rate ε (centers μ) P t :=
      LocalPointEnergyTransport.velocityRate_eq_of_jets ε (centers μ) (fun i => deriv (centers μ i) t)
        (fun i => hjet (hKN (hCenters t ht i)))
        (fun i => SupportedExteriorEnergyCancellation.gradient_slice_eq_of_eqOn hN heq
          (hKN (hCenters t ht i)))
    exact congrArg₂ (fun a b : ℝ => a - b) htime hp
  have hrAE : rawRate ε μ Pe =ᵐ[timeMeasure] rawRate ε μ P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrate t ht
  have hr := hmain.1.congr hrAE
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      energy η ε μ P t = energy η ε μ P 0 + ∫ s in 0..t, rawRate ε μ P s := by
    rw [← hval t ht, hmain.2.2.2 t ht, hval 0 (by simp)]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hrAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr hFTC
  exact ⟨hr, hac, hd, hFTC⟩

end EulerLean.Patch.ClusterCorrectedTransport
