import EulerLean.Patch.OriginalActivatedGeometryContinuation
import EulerLean.Patch.OriginalOrdinaryDonorHistory
import EulerLean.Patch.OriginalMixedTopPastCoverage
import EulerLean.Scales.OutgoingPairGrowthGuardSmall

/-! The original previously measured sections can all be queried at
one stopped physical endpoint. The adjacent donor supplies its original
rotation and elapsed impulse, while every deeper donor uses its own
earlier section and the same physical horizon. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDonorHistoryWindow
open Set Filter MeasureTheory Euler Vortex Scales ClusterCorrectedTransport
open OriginalMaterialDonorQuery OriginalActivatedGeometryContinuation OriginalStageSeparation
open MaterialGeometricFirstExit CorrectedEnergyStatic SourceNormalizationJetsC1
open PresectionReceiverTail PresectionDonorCoverage ActivatedDeepGradientTails
open MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- A donor's entry data are fixed at its actual measured section. -/
structure Donor where
  ta : ℝ
  sout : ℝ
  Tplus : ℝ
  Cgeometry : ℝ
  Rpair : ℝ
  Cpair : ℝ
  Cgrowth : ℝ
  ζ : ℝ
  rotation : Circle

def exitTime (q L : ℝ) (m : ℕ) (v : Donor) : ℝ := time v.ta (tau q L (m+1)) v.sout

/-- True past and future queries for one already produced donor. The
future query tests only the enclosing disks and all other levels.
Its own raw pair and core faces are outputs. -/
def History (q L δ rn ap K Ccover : ℝ) (N m : ℕ) (v : Donor)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ) (u : ℝ→VortexState) : Prop :=
  let n := m+1
  let τ := tau q L n
  let te := exitTime q L m v
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
  0≤v.ta ∧ 0≤v.sout ∧ v.Rpair≤2 ∧ 0≤v.Cgeometry ∧ v.Cgeometry≤Ccover ∧
  (0<te → CompactThrough q L Ccover te n μ) ∧
  ∀ H:ℝ,0<H → H≤1 →
    (∀ t∈Icc (0:ℝ) H,∀ j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t≤δ*R L j) →
    (∀ t∈Icc (0:ℝ) H,∀ j≤N,j≠n → StageBounds q L rn ap j (μ j) (core j t) t) →
    ThroughHorizon q L δ Ccover K H N m Ω μ ∧
    (∀ t∈Icc te H,core n t<d q L n*(ap/64) ∧
      ∀ i l : Fin 4,l≠i → (ap/2)*d q L n<‖centers (μ n) i t-centers (μ n) l t‖) ∧
    (te<H → let S := (H-te)/τ
      OutgoingStageData q L H te S rn ap v.Rpair v.Cpair v.Cgrowth K (v.ζ+(eta q L n)^2) N n Ω μ u v.rotation ∧
      FullAgeImpulseData H q L δ v.Tplus v.Cgeometry K v.ta v.sout S N m Ω μ)

/-- One scale pays the remote clock over every physical interval of length at most one. -/
theorem eventually_growth {q Cg : ℝ} (hq : 3≤q) (hCg : 1≤Cg) :
    ∀ᶠ L : ℝ in atTop,∀ (n:ℕ) (te H E:ℝ),0≤te → te≤H → H≤1 →
    E≤OutgoingPairGrowthGuardSmall.allowance Cg →
    Cg*(E+HierarchyRemoteClockCapsC1.clockCap q L n*((H-te)/tau q L n))≤1/8 := by
  obtain ⟨_,_,L₀,_,_,hPay⟩ := OutgoingPairGrowthGuardSmall.exists_threshold hq hCg 0
  filter_upwards [eventually_ge_atTop L₀] with L hL
  intro n te H E hte heH hH hE
  have hτ := tau_pos q L n
  have hEnd : te+tau q L n*((H-te)/tau q L n)=H := by rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hCap := (HierarchyRemoteClockCapsC1.stage_duration hte (div_nonneg (sub_nonneg.mpr heH) hτ.le) hEnd.le hH).2.1
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hCap E) (zero_le_one.trans hCg)).trans ((hPay L hL).2.2 E hE)

theorem eventually_window {q B δ rn ap : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {C K Ccover : ℝ} {N k : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
      {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ (ψ : ℝ) (v : ℕ→Donor) (θ T:ℝ),k<N →
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    let te := exitTime q L k (v k)
    let U := Higher (·≤·) q L ap k N μ core
    let I := Higher (·<·) q L ap k N μ core
    (∀ m,k≤m → m+1≤N → History q L δ rn ap K Ccover N m (v m) Ω μ μ₀ u ∧ exitTime q L m (v m)≤te) →
    (v k).rotation=Circle.exp θ → te<T → T≤1 →
    (v k).Cgrowth*((v k).ζ+(eta q L (k+1))^2+HierarchyRemoteClockCapsC1.clockCap q L (k+1)*((T-te)/tau q L (k+1)))≤1/8 →
    (∀ t∈Icc (0:ℝ) te,U t) → I te → (∀ t∈Icc (0:ℝ) T,region q L δ rn C k Ω μ μ₀ Weak t) →
    DonorWindow q L δ rn ap K (v k).Rpair (v k).Cpair (v k).Cgrowth (v k).Cgeometry Ccover (v k).Tplus
      (v k).ta (v k).sout (v k).ζ θ T N k Ω μ μ₀ u ∧
    (∀ t∈Icc te T,I t) ∧ ∀ m,k≤m → m+1≤N → ThroughHorizon q L δ Ccover K T N m Ω μ := by
  filter_upwards [OriginalActivatedGeometryContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hr hap hap₁ (u 0)] with L hOuter
  intro hWidth C K Ccover N k hq₀ p e hTag ψ v θ T hk
  dsimp only
  intro hRows hRot hT hT₁ hGrowth hPast hEntry hW
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
  let te := exitTime q L k (v k)
  have hAdj := (hRows k le_rfl hk).1
  have hte : 0≤te := add_nonneg hAdj.1 (mul_nonneg (tau_pos q L (k+1)).le hAdj.2.1)
  have hTest {t:ℝ} (ht:t∈Icc (0:ℝ) T) (hU:Higher (·≤·) q L ap k N μ core t) (j:ℕ) (hj:j≤N) :
      StageBounds q L rn ap j (μ j) (core j t) t := by
    by_cases hjk : j≤k
    · have h := hW t ht ⟨j,Nat.lt_succ_of_le hjk⟩
      exact Or.inl ⟨h.2.2.2,h.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
    · have h := hU j hj (lt_of_not_ge hjk)
      exact Or.inr ⟨h.2,h.1⟩
  obtain ⟨hUp,hStrict,hMacro⟩ := hOuter hWidth p hTag ψ C te T hte hT.le hT₁ hW hPast hEntry (by
    intro H hH hU hMacro j hj hkj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hkm : k≤m := by omega
    have row := hRows m hkm hj
    exact (row.1.2.2.2.2.2.2 H (hte.trans_lt hH.1) (hH.2.trans hT₁) hMacro
      (fun t ht j hj _=>hTest ⟨ht.1,ht.2.trans hH.2⟩ (hU t ht) j hj)).2.1 H ⟨row.2.trans hH.1.le,le_rfl⟩)
  have hMacroW (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) :=
    (hMacro t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le))
  have hAt (m:ℕ) (hkm:k≤m) (hm:m+1≤N) := (hRows m hkm hm).1.2.2.2.2.2.2 T (hte.trans_lt hT) hT₁ hMacroW
    (fun t ht j hj _=>hTest ht (hUp t ht) j hj)
  refine ⟨?_,hStrict,fun m hkm hm=>(hAt m hkm hm).1⟩
  obtain ⟨hStage,hAge⟩ := (hAt k le_rfl hk).2.2 hT
  rw [hRot] at hStage
  refine ⟨hGrowth,hStage,hAge,?_,?_⟩
  · intro j hj
    have hLo := (Finset.mem_Ico.mp hj).1
    have hHi := (Finset.mem_Ico.mp hj).2
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hm : m+1≤N := by omega
    have hkm : k≤m := by omega
    let w := v m
    let t := exitTime q L m w
    let τ := tau q L (m+1)
    let S := (T-t)/τ
    have row := hRows m hkm hm
    have ht : t<T := row.2.trans_lt hT
    have hτ : 0<τ := tau_pos q L (m+1)
    have hS : 0<S := div_pos (sub_pos.mpr ht) hτ
    obtain ⟨hSg,hAg⟩ := (hAt m hkm hm).2.2 ht
    have hEnd : t+τ*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne'];ring
    refine ⟨T,w.ta,w.sout,S,w.ζ+(eta q L (m+1))^2,rn,ap,w.Rpair,w.Cpair,w.Cgrowth,w.Tplus,w.Cgeometry,u,w.rotation,
      hte.trans_lt hT,hT₁,row.1.1,row.1.2.1,hS,row.1.2.2.1,row.1.2.2.2.1,row.1.2.2.2.2.1,row.2,hEnd.ge,hEnd.le,hSg,?_⟩
    simpa only [Nat.succ_sub_one] using hAg
  · intro t ht j hj hkj
    exact ⟨hMacroW t ht j hj,(hUp t ht j hj hkj).2,(hUp t ht j hj hkj).1⟩

end EulerLean.Patch.OriginalDonorHistoryWindow
