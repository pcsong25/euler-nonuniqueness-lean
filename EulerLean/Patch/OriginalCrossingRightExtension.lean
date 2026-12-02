import EulerLean.Patch.OriginalMaterialDonorQuery
import EulerLean.Patch.OriginalPositiveFaceOnHistory

/-! Strict geometry at a stopped section opens an actual right
neighborhood on the same globally defined original Euler evolution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalCrossingRightExtension
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open MaterialCombinedGeometricStop MaterialGeometricFirstExit OriginalMaterialDonorQuery
open QuietHierarchyEulerParameterFamily (Parameters)
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped Topology

/-- All finite raw enclosing radii and all lower chart tests remain
admissible for a nonempty physical interval past the stopped time. -/
theorem extend {q L B δ rn C T : ℝ} {N n : ℕ} {hq₀ : 1<q}
    (hn : n≤N) (hT : T∈Ioo (0:ℝ) 1) (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let W := region q L δ rn C n Ω μ μ₀ Weak
    let I := region q L δ rn C n Ω μ μ₀ Strict
    (∀ t∈Icc (0:ℝ) T,W t) → I T → (∀ t∈Icc (0:ℝ) T,∀ j≤N,ρ j t≤δ*R L j) →
    (∀ j≤N,ρ j T<δ*R L j) →
    ∃ H∈Ioo T 1,(∀ t∈Icc (0:ℝ) H,W t) ∧ (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t≤δ*R L j) := by
  dsimp only
  intro hW hI hM hS
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
  let W := region q L δ rn C n Ω μ μ₀ Weak
  have hNear := Icc_mem_nhds hT.1 hT.2
  have hT' := Ioo_subset_Icc_self hT
  have hCont (j:Fin (N+1)) := continuous_original_monitors p v he ψ j
  have hMN : ∀ᶠ z in 𝓝 T,∀ j:Fin (N+1),ρ j z≤δ*R L j := Filter.eventually_all.mpr (fun j=>
    ((hCont j).2.1.continuousAt hNear |>.eventually (gt_mem_nhds (hS j (Nat.le_of_lt_succ j.isLt)))).mono (fun _ hz=>hz.le))
  have hWN : ∀ᶠ z in 𝓝 T,W z := by
    apply Filter.eventually_all.mpr
    intro j
    let l:Fin (N+1) := ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hn)⟩
    have hj := hI j
    have hC := (hCont l).1.continuousAt hNear |>.eventually (gt_mem_nhds hj.1)
    have hV := (hCont l).2.2.1.continuousAt hNear |>.eventually (gt_mem_nhds hj.2.2.1)
    have hB := (hCont l).2.2.2.continuousAt hNear |>.eventually (isOpen_interior.mem_nhds hj.2.2.2)
    filter_upwards [hC,hV,hB,hMN] with z hc hv hb hm
    exact ⟨hc.le,hm l,hv.le,interior_subset hb⟩
  have hMix := hWN.and (hMN.and (eventually_lt_nhds hT.2))
  obtain ⟨H,hH,hRight⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hMix.filter_mono nhdsWithin_le_nhds)
  refine ⟨H,⟨hH,(hRight (right_mem_Icc.mpr hH.le)).2.2⟩,?_,?_⟩
  · intro t ht
    by_cases hb:t≤T
    · exact hW t ⟨ht.1,hb⟩
    · exact (hRight ⟨le_of_not_ge hb,ht.2⟩).1
  · intro t ht j hj
    by_cases hb:t≤T
    · exact hM t ⟨ht.1,hb⟩ j hj
    · exact (hRight ⟨le_of_not_ge hb,ht.2⟩).2.1 ⟨j,Nat.lt_succ_of_le hj⟩

/-- Positive escape at a stopped original section follows from its
strict endpoint geometry. No derivative or chart extension is an input. -/
theorem eventually_escape {q B δ rn C hStar : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64)
    (hrn : 0<rn) (hr : rn≤1/16) (hC : 1≤C) (hh : 0<hStar) :
    ∀ᶠ L : ℝ in atTop,∀ {T ε η : ℝ} {N : ℕ} {hq₀ : 1<q}, T∈Ioo (0:ℝ) 1 →
    ∀ degrees : Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ→VortexState)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (ψ:ℝ) (n:Fin (N+1)),(n:ℕ)<N →
    let Ω := (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let D := physicalDifference q L n μ
    D T=hStar → (∀ t∈Icc (0:ℝ) T,region q L δ rn C n Ω (μ 1) μ₀ Weak t) →
    region q L δ rn C n Ω (μ 1) μ₀ Strict T → (∀ t∈Icc (0:ℝ) T,∀ j≤N,ρ j t≤δ*R L j) →
    (∀ j≤N,ρ j T<δ*R L j) →
    ∃ v : ℝ,HasDerivAt D v T ∧ (lambda/4*hStar)/tau q L n≤v ∧ 0<v ∧ ∀ᶠ z in 𝓝[>] T,hStar<D z := by
  filter_upwards [OriginalPositiveFaceOnHistory.eventually_transverse (B:=B) hq hδ hδ₁ hrn hr hC hh] with L hFaces
  intro T ε η N hq₀ hT degrees hN p u eQ eT hQ hTag hMatch ψ n hn
  dsimp only
  intro hD hW hI hM hS
  obtain ⟨H,hH,hWH,hMH⟩ := extend hn.le hT p (u 0) hTag ψ hW hI hM hS
  let j:Fin ((n:ℕ)+1) := ⟨n,Nat.lt_succ_self _⟩
  exact hFaces (hT.1.trans hH.1) hH.2.le degrees hN p u eQ eT hQ hTag hMatch ψ n hn hMH
    (fun t ht=>(hWH t ht j).2.2.2) (fun t ht=>(hWH t ht j).1) (fun t ht=>(hWH t ht j).2.2.1)
    T ⟨hT.1,hH.1⟩ hD

end EulerLean.Patch.OriginalCrossingRightExtension
