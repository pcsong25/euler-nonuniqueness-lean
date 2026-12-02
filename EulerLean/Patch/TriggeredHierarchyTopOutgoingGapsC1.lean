import EulerLean.Patch.TriggeredHierarchyTopSeparatedPrefixC1
import EulerLean.Patch.SourceOutgoingQueryGapsC1

/-!
# Actual top outgoing centroid and active-core gaps on the same prefix

Printed30--32,41--42,69. The original top separated-prefix producer is
called ONCE; its whole prefix and every output are retained. The actual
current-query theorem supplies all six point gaps and every ordered
centroid/core and nested core/core gap, with the source radius included.
No desired gap, moment, phase, transport or improvement law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopOutgoingGapsC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B K a ap Rpair C : ℝ} {N : ℕ} {hq : 1 < q}
    (ha : a < 0) (hK : 16 ≤ K) (hap : 0 < ap) (hap1 : ap < 1) (hC : 1 ≤ C)
    (hEta : Scales.eta q L N < Rpair) (hapmax : ap ≤ 1/2) (hRpairmax : Rpair ≤ ap/64)
    (u : ℝ → VortexState)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2 = 1)
    (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2)
    (hC0 : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR : Intrinsic.R (u 0).1 (u 0).2 = 8*K^2)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ N i
    let μ0 := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ N i
    let d := Scales.d q L N
    let τ := Scales.tau q L N
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((e ψ).vorticity t))
    let σ := SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ)
    let y := fun t i => center (CanonicalSpatialRescaling.density d 1 (μ i t))
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ContinuousOn σ (Icc (0 : ℝ) T) ∧
      ContinuousOn (fun t => ∑ i : Fin 4, variance (μ i t)) (Icc (0 : ℝ) T) ∧
      ContinuousOn y (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume ∧
          Integrable (fun z : Plane => CanonicalSpatialRescaling.density d 1 (μ i t) z • z) volume ∧
          y t i = d⁻¹ • center (μ i t)) ∧
        σ t < d*Rpair ∧ (∑ i : Fin 4, variance (μ i t)) < 8*C*(Scales.a q L N)^2 ∧
        (ap < ‖GeneralPairs.d₁ (y t)‖ ∧ ‖GeneralPairs.d₁ (y t)‖ < 2) ∧
        (ap < ‖GeneralPairs.d₂ (y t)‖ ∧ ‖GeneralPairs.d₂ (y t)‖ < 2) ∧
        (K+t/τ)/4 < ‖GeneralPairs.q (y t)‖ ∧ ‖GeneralPairs.q (y t)‖ < 7*(K+t/τ) ∧
        ∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (center (μ i t)) (d*Rpair) → μ i t x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ i j : Fin 4, i ≠ j → ap*d ≤ ‖center (μ i t)-center (μ j t)‖) ∧
        (∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i, ∀ᵐ x ∂(volume : Measure Plane),
          μ j t x ≠ 0 → ap*d/2 ≤ ‖center (μ i t)-x‖) ∧
        ∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane), μ i t x ≠ 0 →
          ∀ j ∈ Finset.univ.erase i, ∀ᵐ z ∂(volume : Measure Plane),
            μ j t z ≠ 0 → ap*d/2 ≤ ‖x-z‖ := by
  dsimp only
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ N i
  let μ0 := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ N i
  let d := Scales.d q L N
  let τ := Scales.tau q L N
  let y := fun t i => center (CanonicalSpatialRescaling.density d 1 (μ i t))
  have hd : 0 < d := Scales.d_pos q L N
  have hτ : 0 < τ := Scales.tau_pos q L N
  have hRp : 0 < Rpair := (Scales.eta_pos q L N).trans hEta
  have hrSmall : Rpair ≤ ap/8 := hRpairmax.trans (by linarith only [hap])
  obtain ⟨T,hT,hT1,hσC,hVarC,hyC,hPrefix⟩ :=
    TriggeredHierarchyTopSeparatedPrefixC1.exists_prefix ha hK hap hap1 hC hEta u hu hfree
      hA hV hU hC0 hR p he ψ
  obtain ⟨hFlow,_,_,_,_,hTr,hInit,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  refine ⟨T,hT,hT1,hσC,hVarC,hyC,hPrefix,?_⟩
  intro t ht
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hT1⟩
  have hP := hPrefix t ht
  have hCore (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportMoment.centroid (μ i) t) (d*Rpair) → μ i t x = 0 := by
    filter_upwards [hP.2.2.2.2.2.2.2 i] with x hx hout
    exact hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hD : 4 ≤ (K+t/τ)/4 := by
    have htime : 0 ≤ t/τ := div_nonneg ht.1 hτ.le
    linarith only [hK,htime]
  have hY (i : Fin 4) : y t i = d⁻¹ • TransportMoment.centroid (μ i) t :=
    (hP.1 i).2.2
  have hG := SourceOutgoingQueryGapsC1.at_time hd hD hap hapmax hRp.le hrSmall hFlow
    μ μ0 (hTr N) (fun i => (hInit N le_rfl i).2.1) t ht1 (0 : Plane) hCore (by
      change (K+t/τ)/4 ≤ ‖GeneralPairs.q (fun i => d⁻¹ • (TransportMoment.centroid (μ i) t-0))‖ ∧ _
      simp only [sub_zero,←hY]
      exact ⟨hP.2.2.2.2.2.1.le,hP.2.2.2.1.1.le,hP.2.2.2.1.2.le,
        hP.2.2.2.2.1.1.le,hP.2.2.2.2.1.2.le⟩)
  exact hG.2

end EulerLean.Patch.TriggeredHierarchyTopOutgoingGapsC1
