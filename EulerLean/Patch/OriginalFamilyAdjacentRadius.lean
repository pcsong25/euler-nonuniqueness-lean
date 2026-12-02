import EulerLean.Patch.OriginalReceiverStoppedHistory
import EulerLean.Patch.SourceChartPhysicalPairGapC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-! Actual half-gap radii and closed physical carriers on the original
stopped family. Ordinary source and upper geometric stops supply every index. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFamilyAdjacentRadius
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling ClusterCorrectedTransport
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem on_original_tags {q L B δ T rn ap : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hT : T ≤ 1) (hrn : 0 < rn) (hrnmax : rn ≤ ap/64)
    (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    let core := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k))
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ s=>Z s+(R L k:Plane)) t ≤ δ*R L k) →
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ n,CenteredChart.axesCLM
      (fun i=>center (density (d q L k) 1 (μ k i t))) ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ n,core k t ≤ d q L k*rn) →
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,n < k → ∀ i j : Fin 4,j≠i →
      (ap/2)*d q L k ≤ ‖centers (μ k) i t-centers (μ k) j t‖) →
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,n < k → core k t ≤ d q L k*(ap/64)) →
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,∀ i : Fin 4,
      Integrable (fun x:Plane=>μ k i t x • x) volume ∧
      Integrable (fun y:Plane=>density (d q L k) 1 (μ k i t) y • y) volume ∧
      center (density (d q L k) 1 (μ k i t))=(d q L k)⁻¹ • center (μ k i t)) ∧
    let radius := fun _ : ℕ=>ap/2
    (∀ k : ℕ,ap/2 ≤ radius k ∧ radius k ≤ 1) ∧
    (∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,∀ i j : Fin 4,i≠j →
      radius k*d q L k ≤ ‖center (μ k i t)-center (μ k j t)‖) ∧
    ∀ t ∈ Icc (0:ℝ) T,∀ k ≤ N,∀ i : Fin 4,∀ᵐ y ∂(volume:Measure Plane),
      y∉Metric.closedBall (center (μ k i t)) (radius k*d q L k/32) → μ k i t y=0 := by
  dsimp only
  intro hMacro hBox hCore hHighGap hHighCore
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
  let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
  let core := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k))
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hTime {t:ℝ}(ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT⟩
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ hT p v hTag ψ hMacro
  have hTopNow (t:ℝ)(ht:t∈Icc (0:ℝ) T)(k:ℕ)(hk:k≤N)(i:Fin 4):MemLp (μ k i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr k i) (hProps k hk i).2.1 t (hTime ht)).1
  have hMom (t:ℝ)(ht:t∈Icc (0:ℝ) T)(k:ℕ)(hk:k≤N)(i:Fin 4) :=
    SourceProbabilityMoments.centroid (d_pos q L k) (hTopNow t ht k hk i) (hCar t ht k hk i)
  have hReg (k:ℕ)(hk:k≤N) := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hFlow hΩ h1 hTop
    (μ k) (μ₀ k) (hTr k) (fun i=>(hProps k hk i).1) (fun i=>(hProps k hk i).2.1)
    (fun i=>(hProps k hk i).2.2.1) (fun i=>(hProps k hk i).2.2.2.1)
    (fun i=>(hProps k hk i).2.2.2.2.1) (fun i=>(hProps k hk i).2.2.2.2.2) (R L k:Plane)
  have hSupport (t:ℝ)(ht:t∈Icc (0:ℝ) T)(k:ℕ)(hk:k≤N):
      ∀ i:Fin 4,∀ᵐ y ∂(volume:Measure Plane),
      y∉Metric.closedBall (center (μ k i t)) ((ap/2)*d q L k/32) → μ k i t y=0 := by
    have hBound : core k t ≤ d q L k*(ap/64) := by
      by_cases hkn:k≤n
      · exact (hCore t ht k hkn).trans (mul_le_mul_of_nonneg_left hrnmax (d_pos q L k).le)
      · exact hHighCore t ht k hk (Nat.lt_of_not_ge hkn)
    have hPhysical := ((hReg k hk).2.2.2.2.1 t (hTime ht) (d q L k*(ap/64)) (mul_nonneg (d_pos q L k).le (div_nonneg hap.le (by norm_num)))).mp hBound
    rw [show (ap/2)*d q L k/32=d q L k*(ap/64) by ring]
    exact hPhysical
  refine ⟨hMom,fun _=>⟨le_rfl,by linarith only [hapmax]⟩,?_,hSupport⟩
  intro t ht k hk i j hij
  have hd := d_pos q L k
  by_cases hkn:k≤n
  · have hPhysical := ((hReg k hk).2.2.2.2.1 t (hTime ht) (d q L k*rn) (mul_nonneg hd.le hrn.le)).mp (hCore t ht k hkn)
    have hNormal (l:Fin 4):∀ᵐ y ∂(volume:Measure Plane),
        y∉Metric.ball (center (density (d q L k) 1 (μ k l t))) (2*rn) → density (d q L k) 1 (μ k l t) y=0 := by
      have hh := (SourceCenteredCarrierScalingC1.properties hd (hTopNow t ht k hk l) (hCar t ht k hk l)).2.2.2.mp (hPhysical l)
      filter_upwards [hh] with y hy hout
      exact hy (fun hin=>hout (Metric.closedBall_subset_ball (by linarith only [hrn] : rn<2*rn) hin))
    obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩ := SourceQuietChartPaths.coordinates (hBox t ht k hkn)
    have hGap := (SourceChartPhysicalPairGapC1.properties hd (fun l=>μ k l t) (hTopNow t ht k hk)
      (fun _=>Z t+(R L k:Plane)) (fun _=>δ*R L k) (hCar t ht k hk) hA hU hV hξ hChart hNormal).2.1 i j hij
    change d q L k/2 ≤ ‖center (μ k i t)-center (μ k j t)‖ at hGap
    have hCoef : ap/2 ≤ (1:ℝ)/2 := by linarith only [hapmax]
    exact ((mul_le_mul_of_nonneg_right hCoef hd.le).trans_eq (by ring)).trans hGap
  · exact hHighGap t ht k hk (Nat.lt_of_not_ge hkn) i j hij.symm

end EulerLean.Patch.OriginalFamilyAdjacentRadius
