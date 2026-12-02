import EulerLean.Patch.UniformInitialVarianceBudgetC1
import EulerLean.Patch.TransportedCompactMatchingStreamC0

/-!
# C1 neutral-pair variance from one internally constructed matching potential

Source PDF25,80--81. Constants precede all original transported data.
Closed4r field/Jacobian C0 and spatial smoothness/div0 construct ONE
compact matching P. The SAME P enters the genuine interior3r C1 energy
and variance engine. No potential, energy law or variance certificate is
input. Actual hierarchy applications must choose the technical radius:
with rTechnical=3*rNative/4,4rTechnical=3rNative, while2rTechnical lies
inside native2r. The honest rTechnical<=ell/16 factory guard is retained;
no unavailable4rNative regularity or automatic margin is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformInitialGivenVarianceBudgetHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport
open scoped ENNReal Topology

theorem uniform_initial {r ell A₀ : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hA₀ : 0 ≤ A₀) :
    ∃ R > 0, R < r ∧ R ≤ ell / 16 ∧ ∃ δ > 0, δ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧
      ∀ (Cinit : ℝ), 0 ≤ Cinit → ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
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
  obtain ⟨R,hR,hRr,hRl,δ,hδ,hδ1,η₀,hη₀,hη01,hη0R,hAll⟩ :=
    UniformInitialVarianceBudgetHelper.uniform_initial hr hell hA₀
  refine ⟨R,hR,hRr,hRl,δ,hδ,hδ1,η₀,hη₀,hη01,hη0R,?_⟩
  intro Cinit hCinit
  obtain ⟨C,hC,hVariance⟩ := hAll Cinit hCinit
  refine ⟨C,hC,?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep hVC hSlice hGC hDiv hV hG
    A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 2) (hne : i≠j) :
      ell≤‖centers μ i t-centers μ j t‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hsep t ht
    · change ell≤‖centroid (μ 1) t-centroid (μ 0) t‖
      rw [norm_sub_rev]
      exact hsep t ht
    · exact (hne rfl).elim
  obtain ⟨P,Bspace,hP,hPSlice,hDP,hHP,hComp,hBspace,hPspace,hMatch⟩ :=
    TransportedCompactMatchingStreamC0.exists_compact_stream hT hr hrl strengths μ μ₀
      hflow htransport h1 hc hμ hu hU hspeed hsep' hVC hSlice hGC hDiv
  have hSmall : 3*r≤4*r := by
    calc
      _≤3*r+r := le_add_of_nonneg_right hr.le
      _=4*r := by ring
  have hStream (i : Fin 2) (t : ℝ) (ht : t∈Icc (0:ℝ) T) (x : Plane)
      (hx : x∈Metric.ball (centers μ i t) (3*r)) :
      perp (gradient (fun y=>P (t,y)) x)=exterior μ u t x :=
    (hMatch i t ht x (Metric.ball_subset_closedBall hx)).1
  have hv := hVariance hη hηη hT μ μ₀ hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu hU hspeed hs hsep P hP hPSlice hV hG
    (fun i t ht=>(hSlice i t ht).mono (Metric.ball_subset_ball hSmall))
    (fun i t ht x hx=>hDiv i t (Ioo_subset_Icc_self ht) x (Metric.ball_subset_ball hSmall hx))
    hStream A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti hbudget
  exact ⟨P,Bspace,hP,hPSlice,hDP,hHP,hComp,hBspace,hPspace,hMatch,hv.1,hv.2⟩

end EulerLean.Patch.UniformInitialGivenVarianceBudgetHelper
