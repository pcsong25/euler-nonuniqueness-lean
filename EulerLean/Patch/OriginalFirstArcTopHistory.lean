import EulerLean.Patch.OriginalMixedTopPastCoverage
import EulerLean.Patch.OriginalActivatedGeometryContinuation

/-! For the first ordinary arc the only older donor is the original
top pair. Its mixed-history estimate supplies all tested improvements
and its prior support on the entire history up to the positive section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFirstArcTopHistory
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalMaterialDonorQuery MaterialGeometricFirstExit OriginalStageSeparation
open OriginalActivatedGeometryContinuation PresectionDonorCoverage
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem tested {q L B δ rn ap Rp Cp Cg K : ℝ} {N n : ℕ} {hq₀ : 1<q}
    (hR : Rp≤ap/64) (hn : N=n+1) (p : Parameters q L B N) (u : ℝ→VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hTop : OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rp Cp Cg K N p u e)
    (ψ T : ℝ) (hT : 0<T) (hT₁ : T≤1) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ z=>Z z+(R L j:Plane)) t≤δ*R L j) →
    (∀ t∈Icc (0:ℝ) T,∀ j<N,StageBounds q L rn ap j (μ j) (core j t) t) →
    (∀ t∈Icc (0:ℝ) T,Higher (·<·) q L ap n N μ core t) ∧
      ∀ Ccover≥(0:ℝ),∀ H≤T,ThroughHorizon q L δ Ccover K H N n Ω μ := by
  dsimp only
  intro hM hStages
  obtain ⟨_,hPast,hRaw⟩ := hTop ψ T hT hT₁ hM hStages
  refine ⟨?_,hPast n hn⟩
  intro t ht j hj hnj
  have hEq : j=N := by omega
  subst j
  obtain ⟨hCore,_,hPairs,_⟩ := hRaw n hn 0 le_rfl T le_rfl t ht
  exact ⟨hCore.trans_le (mul_le_mul_of_nonneg_left hR (d_pos q L N).le),fun i l hil=>hPairs i l hil.symm⟩

theorem eventually_before_section {q B δ rn ap : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {Rp Cp Cg K C ta : ℝ} {N n : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
      {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
    OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rp Cp Cg K N p u e →
    Rp≤ap/64 → N=n+1 → 0<ta → ta≤1 → ∀ ψ : ℝ,
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    (∀ t∈Icc (0:ℝ) ta,region q L δ rn C n Ω μ μ₀ Weak t) →
    (∀ t∈Icc (0:ℝ) ta,∀ j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ z=>Z z+(R L j:Plane)) t≤δ*R L j) ∧
    (∀ t∈Icc (0:ℝ) ta,Higher (·≤·) q L ap n N μ core t) ∧
      ∀ Ccover≥(0:ℝ),∀ H≤ta,ThroughHorizon q L δ Ccover K H N n Ω μ := by
  filter_upwards [OriginalMaterialMacroContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hr hap hap₁ (u 0)] with L hMacro
  intro hWidth Rp Cp Cg K C ta N n hq₀ p e hTag hTop hRp hn hta hta₁ ψ
  dsimp only
  intro hW
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j) F (centers (μ j))
  have hLow (t:ℝ) (ht:t∈Icc (0:ℝ) ta) (j:ℕ) (hj:j<N) :
      StageBounds q L rn ap j (μ j) (core j t) t := by
    have h := hW t ht ⟨j,by omega⟩
    exact Or.inl ⟨h.2.2.2,h.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
  obtain ⟨hM,_⟩ := hMacro hWidth p hTag ψ ta hta.le hta₁ (by
    intro H hH hM
    have hPre (t:ℝ) (ht:t∈Icc (0:ℝ) H) := hLow t ⟨ht.1,ht.2.trans hH.2⟩
    have hRun := (tested hRp hn p u hTop ψ H hH.1 (hH.2.trans hta₁) hM hPre).1
    intro t ht j hj
    by_cases h:j<N
    · exact hPre t ht j h
    · have hnj : n<j := by omega
      have h := hRun t ht j hj hnj
      exact Or.inr ⟨fun i l hil=>(h.2 i l hil).le,h.1.le⟩)
  have hWeakM (t:ℝ) (ht:t∈Icc (0:ℝ) ta) (j:ℕ) (hj:j≤N) :=
    (hM t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
  have hRun := tested hRp hn p u hTop ψ ta hta hta₁ hWeakM hLow
  refine ⟨hWeakM,?_,hRun.2⟩
  intro t ht j hj hnj
  have h := hRun.1 t ht j hj hnj
  exact ⟨h.1.le,fun i l hil=>(h.2 i l hil).le⟩

end EulerLean.Patch.OriginalFirstArcTopHistory
