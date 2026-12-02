import EulerLean.Patch.OriginalStageSeparation
import EulerLean.Patch.OriginalMaterialDonorQuery

/-! Before a positive section the small chart supplies a strict margin
for the raw core and all six physical pair distances at every dormant level. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalSmallChartActivation
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling ClusterCorrectedTransport OriginalMaterialDonorQuery MaterialGeometricFirstExit
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem before_section {q L B δ rn ap C T : ℝ} {N n : ℕ} {hq₀ : 1<q}
    (hδ : 0≤δ) (hT : T≤1) (hrn : 0<rn) (hrnmax : rn≤ap/64) (hap : ap≤1/2)
    (hn : n≤N) (p : Parameters q L B N) (v : VortexState)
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
    (∀ t∈Icc (0:ℝ) T,region q L δ rn C n Ω μ μ₀ Weak t) →
    ∀ t∈Icc (0:ℝ) T,∀ k≤n,core k t<d q L k*(ap/64) ∧
      ∀ i j : Fin 4,j≠i → (ap/2)*d q L k<‖centers (μ k) i t-centers (μ k) j t‖ := by
  dsimp only
  intro hM hW
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ hT p v he ψ hM
  obtain ⟨hF,hΩ,hOne,hInf,_,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ

  intro t ht k hkn
  have hk := hkn.trans hn
  let l : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hkn⟩
  have hSource := hW t ht l
  have hd := d_pos q L k
  have hHalf := hSource.1
  have hBox := hSource.2.2.2
  refine ⟨hHalf.trans_lt (mul_lt_mul_of_pos_left ((half_lt_self hrn).trans_le hrnmax) hd),?_⟩
  intro i j hij
  have hCore := hHalf.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) hd.le)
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
  have hPrice := mul_lt_mul_of_pos_right (by linarith only [hap] : ap/2<1/2) hd
  exact (hPrice.trans_eq (by ring : (1/2:ℝ)*d q L k=d q L k/2)).trans_le hGap

end EulerLean.Patch.OriginalSmallChartActivation
