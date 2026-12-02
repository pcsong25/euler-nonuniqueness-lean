import EulerLean.Patch.OriginalFamilyAdjacentRadius

/-! Physical pair and core estimates at any time in a mixed history.
Different levels and times can be in the small chart, compact arc or
outgoing regime, with the same four labels throughout. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalStageSeparation
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling ClusterCorrectedTransport
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The alternative only records the current ordinary source chart or the
separated geometry of the compact arc and outgoing pair. -/
def StageBounds (q L rn ap : ℝ) (k : ℕ) (μ : Fin 4→ℝ→Plane→ℝ) (core t : ℝ) : Prop :=
  (CenteredChart.axesCLM (fun i=>center (density (d q L k) 1 (μ i t)))∈SourceQuietChartClosure.sourceBox ∧
    core≤d q L k*rn) ∨
  ((∀ i j : Fin 4,j≠i → (ap/2)*d q L k≤‖centers μ i t-centers μ j t‖) ∧ core≤d q L k*(ap/64))

theorem on_tests {q L B δ rn ap T : ℝ} {N : ℕ} {hq₀ : 1<q}
    (hδ : 0≤δ) (hT : T≤1) (hrn : 0<rn) (hrnmax : rn≤ap/64) (hap : ap≤1/2)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let core := fun k=>SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ k))
    (∀ t∈Icc (0:ℝ) T,∀ k≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ z=>Z z+(R L k:Plane)) t≤δ*R L k) →
    (∀ t∈Icc (0:ℝ) T,∀ k≤N,StageBounds q L rn ap k (μ k) (core k t) t) →
    (∀ t∈Icc (0:ℝ) T,∀ k≤N,∀ i j : Fin 4,j≠i → (ap/2)*d q L k≤‖centers (μ k) i t-centers (μ k) j t‖) ∧
    ∀ t∈Icc (0:ℝ) T,∀ k≤N,core k t≤(ap/2)*d q L k/32 := by
  dsimp only
  intro hM hStages
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ hT p v he ψ hM
  obtain ⟨hF,hΩ,hOne,hInf,_,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  constructor
  · intro t ht k hk i j hij
    rcases hStages t ht k hk with ⟨hBox,hCore⟩|hHigh
    · have hd := d_pos q L k
      have ht1 : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT⟩
      have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hF hΩ hOne hInf (μ k) (μ₀ k) (hTr k)
        (fun l=>(hTags k hk l).1) (fun l=>(hTags k hk l).2.1) (fun l=>(hTags k hk l).2.2.1)
        (fun l=>(hTags k hk l).2.2.2.1) (fun l=>(hTags k hk l).2.2.2.2.1) (fun l=>(hTags k hk l).2.2.2.2.2) (R L k:Plane)
      have hSmall := ((hReg.2.2.2.2.1 t ht1 _ (mul_nonneg hd.le hrn.le)).mp hCore)
      have hTop (l:Fin 4) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr k l) (hTags k hk l).2.1 t ht1).1
      have hNormal (l:Fin 4) : ∀ᵐ y∂(volume:Measure Plane),y∉Metric.ball (center (density (d q L k) 1 (μ k l t))) (2*rn) →
          density (d q L k) 1 (μ k l t) y=0 := by
        have hh := (SourceCenteredCarrierScalingC1.properties hd (hTop l) (hCar t ht k hk l)).2.2.2.mp (hSmall l)
        filter_upwards [hh] with y hy ho
        exact hy (fun hin=>ho (Metric.closedBall_subset_ball (by linarith only [hrn] : rn<2*rn) hin))
      obtain ⟨_,_,hA,hU,hV,hξ,θ,hChart⟩ := SourceQuietChartPaths.coordinates hBox
      have hGap := (SourceChartPhysicalPairGapC1.properties hd (fun l=>μ k l t) hTop
        (fun _=>Z t+(R L k:Plane)) (fun _=>δ*R L k) (hCar t ht k hk) hA hU hV hξ hChart hNormal).2.1 i j hij.symm
      have hLe : ap/2≤(1:ℝ)/2 := by linarith only [hap]
      exact ((mul_le_mul_of_nonneg_right hLe hd.le).trans_eq (by ring)).trans hGap
    · exact hHigh.1 i j hij
  · intro t ht k hk
    rw [show (ap/2)*d q L k/32=d q L k*(ap/64) by ring]
    rcases hStages t ht k hk with hLower|hHigh
    · exact hLower.2.trans (mul_le_mul_of_nonneg_left hrnmax (d_pos q L k).le)
    · exact hHigh.2

end EulerLean.Patch.OriginalStageSeparation
