import EulerLean.Patch.GivenNeutralPairVarianceConcentrationC1
import EulerLean.Patch.SourceInitialRearrangement

/-!
# Neutral-pair variance from genuine essential initial compact carriers

Source PDF25,80--81. The explicit compact indicator representatives are
AE equal to the SAME original initial tags. Initial one/Top, positivity,
height, mass, variance plus deficit and exact transport transfer before
ONE call to the genuine given-field C1 neutral-pair theorem.
Constants precede ALL data and compact carriers. Its ONE internally
constructed matching potential and SAME current densities, actual pair
energy, exterior, original flow, clock and technical budget are retained.
No pointwise compact support of the supplied initial representatives,
initial zero deficit, incoming potential/energy law, moment24, support
improvement, inherited concentration or nonexit is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EssentialInitialGivenNeutralPairVarianceConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport
open scoped ENNReal Topology

theorem exists_constants {r ell A₀ Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ell / 16 ∧ ∃ δ > 0, δ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (K : Fin 2 → Set Plane) (_hK : ∀ i, IsCompact (K i))
    (_hcarrier : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ K i → μ₀ i x = 0)
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    (_hVC : ∀ i, ContinuousOn (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centers μ i t) (4*r)))
    (_hGC : ∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (exterior μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (exterior μ u t) x).toLinearMap = 0)
    (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (_hG : ∀ i, ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t)
    (_hcross : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
      ∃ (P : ℝ × Plane → ℝ) (Bspace : Set Plane),
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact Bspace ∧ (∀ t x, x ∉ Bspace → P (t,x)=0) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.closedBall (centers μ i t) (3*r),
        perp (gradient (fun y => P (t,y)) x)=exterior μ u t x ∧
        fderiv ℝ (fun z => perp (gradient (fun y => P (t,y)) z)) x=fderiv ℝ (exterior μ u t) x) ∧
      IntervalClusterEnergy.EnergyLaw T (NeutralPairEnergyTransport.energy η μ P)
        (NeutralPairEnergyRateC1.radialSourceRate μ u) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∑ i, (variance (μ i t) + deficit η (μ i t))) +
          |NeutralPairEnergyTransport.energy η μ P t| ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) := by
  obtain ⟨R,hR,hRr,hRl,δ,hδ,hδ1,η₀,hη₀,hη01,hη0R,C,hC,hGiven⟩ :=
    GivenNeutralPairVarianceConcentrationC1.exists_constants hr hell hrl hA₀ hCinit
  refine ⟨R,hR,hRr,hRl,δ,hδ,hδ1,η₀,hη₀,hη01,hη0R,C,hC,?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass
    K hK hcarrier hinit hμ hu U hU hspeed hs hsep hVC hSlice hGC hDiv hV hG
    A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget
  classical
  let ν₀ (i : Fin 2) : Plane → ℝ := SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  have hEq (i : Fin 2) : ν₀ i =ᵐ[volume] μ₀ i :=
    SourceInitialRearrangement.compactRepresentative_ae_eq (hcarrier i)
  have hCompact (i : Fin 2) : HasCompactSupport (ν₀ i) :=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (hK i) (μ₀ i)
  have hν1 (i : Fin 2) : MemLp (ν₀ i) 1 volume := (memLp_congr_ae (hEq i)).mpr (h1 i)
  have hνTop (i : Fin 2) : MemLp (ν₀ i) ⊤ volume := (memLp_congr_ae (hEq i)).mpr (hTop i)
  have hνpos (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν₀ i x := by
    filter_upwards [hEq i,hpos i] with x he hp
    rwa [he]
  have hνheight (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Plane), ν₀ i x ≤ (Real.pi * η^2)⁻¹ := by
    filter_upwards [hEq i,hheight i] with x he hh
    rwa [he]
  have hνmass (i : Fin 2) : (∫ x : Plane, ν₀ i x) = 1 :=
    (integral_congr_ae (hEq i)).trans (hmass i)
  have hνtransport (i : Fin 2) : Flow.ExactTransportOn T (μ i) (ν₀ i) X :=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνinit (i : Fin 2) : variance (ν₀ i) + deficit η (ν₀ i) ≤ Cinit * η^2 := by
    have hh := VarianceConcentration.variance_deficit_congr (hEq i) η
    rw [hh.1,hh.2]
    exact hinit i
  exact hGiven hη hηη hT μ ν₀ hflow hνtransport hν1 hνTop hνpos hνheight hνmass
    hCompact hνinit hμ hu hU hspeed hs hsep hVC hSlice hGC hDiv hV hG
    A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget

end EulerLean.Patch.EssentialInitialGivenNeutralPairVarianceConcentrationC1
