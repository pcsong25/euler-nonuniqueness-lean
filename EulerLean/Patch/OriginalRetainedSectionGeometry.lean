import EulerLean.Patch.OriginalAmplificationTrace
import EulerLean.Patch.OriginalAmplificationMeasuredArc
import EulerLean.Patch.OriginalTimewiseCoreSupport

/-! On the retained original shot, the positive sections control the
entire preceding physical interval. At the final section all levels
satisfy the enclosing disk and separation tests at the same times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalRetainedSectionGeometry
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalSectionTimeContinuity
open OriginalAmplificationState OriginalAmplificationTrace OriginalAmplificationMeasuredArc
open OriginalTimewiseCoreSupport OriginalStageSeparation MaterialCombinedGeometricStop
open OriginalMaterialDonorQuery SourceNormalizationJetsC1 MaterialGeometricFirstExit
open scoped Topology ENNReal

variable {s : Settings} {N : ℕ} {hq₀ : 1<s.q}

def Tested (f : FiniteFamily s N hq₀) (ψ H : ℝ) : Prop :=
  let μ := f.tags ψ 1
  let μ₀ := f.initialTags ψ
  let Ω := f.vorticities ψ 1
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  (∀ t∈Icc (0:ℝ) H,∀ j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
    (fun _ z=>Z z+(R s.L j:Plane)) t≤s.δ*R s.L j) ∧
  ∀ t∈Icc (0:ℝ) H,∀ j≤N,StageBounds s.q s.L s.rn s.ap j (μ j)
    (SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)) t) t

theorem tested_at_zero (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ) {x : ℝ} {r : ℕ}
    (hTrace : Retained f shoot r x) (hr : 0≤s.rn) :
    Tested f (shoot x) (positiveTime f shoot 0 x) := by
  obtain ⟨J,hx,hState⟩ := hTrace 0 (Nat.zero_le r)
  obtain ⟨_,_,_,_,_,_,_,_,_,hPast⟩ := hState.2.2.2.2.2 x hx
  obtain ⟨_,_,_,_,_,_,hW,_,hHigher,hMacro⟩ := hPast
  refine ⟨hMacro,?_⟩
  intro t ht j hj
  cases j with
  | zero =>
    have h := hW t ht 0
    exact Or.inl ⟨h.2.2.2,h.1.trans (mul_le_mul_of_nonneg_left (half_le_self hr) (d_pos s.q s.L 0).le)⟩
  | succ j =>
    have h := hHigher t ht (j+1) hj (Nat.zero_lt_succ j)
    exact Or.inr ⟨h.2,h.1⟩

/-- Retain the original age back to zero even when the donor entered
at a strictly positive physical time. -/
theorem current (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ) {x : ℝ} {j : ℕ} {J : Frame}
    (hj : j≤N) (hx : x∈Icc J.left J.right) (hState : State f shoot j J)
    (hEnt : 0≤s.ent (kind N j))
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered) :
    ∀ t∈Icc (0:ℝ) (positiveTime f shoot j x),∀ i:Fin 4,
      CoreAt s.q s.L (s.C*(2:ℝ)^(2/5:ℝ)) j (f.tags (shoot x) 1 j i t) := by
  let μ := f.tags (shoot x)
  let D := physicalDifference s.q s.L j μ
  let te := exitTime s.q s.L j (J.donors x j)
  let ta := positiveTime f shoot j x
  obtain ⟨_,_,_,_,_,hte,_,_,hSec,hPast⟩ := hState.2.2.2.2.2 x hx
  obtain ⟨_,hEntry,hTa,_,hHit,hEarlier,_⟩ := hPast
  obtain ⟨v,hv,hD,_,_,hPrior,_,hCur,_⟩ := hSec
  let T := time te (tau s.q s.L j) v
  have hT : 0≤T := add_nonneg hte (mul_nonneg (tau_pos s.q s.L j).le (hEnt.trans hv.1.le))
  have hEq : T=ta := by
    apply le_antisymm
    · by_contra! h
      exact ((le_abs_self (D ta)).trans_lt (hPrior ta ⟨hEntry.le,h⟩)).ne hHit
    · by_contra! h
      exact ((le_abs_self (D T)).trans_lt (hEarlier T ⟨hT,h⟩)).ne hD
  intro t ht i
  obtain ⟨hTop,_,_,hCarrier⟩ := original_carrier f.p (s.u 0) hTag (shoot x) j hj t ⟨ht.1,ht.2.trans hTa.2.le⟩ i
  have hPos : 0<T := hTa.1.trans_eq hEq.symm
  have hMem : t∈Icc (0:ℝ) T := ⟨ht.1,ht.2.trans_eq hEq.symm⟩
  exact from_current hCur hPos t hMem i hTop hCarrier

/-- A later outgoing query uses the same physical horizon as the
terminal tests, including the exit point and the endpoint itself. -/
theorem outgoing (f : FiniteFamily s N hq₀) {ψ H : ℝ} {m : ℕ} {v : Donor}
    (hq : 3≤s.q) (hL : 0≤s.L) (hC : 0≤v.Cpair) (hm : m+1≤N)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    (hHistory : History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N m v (f.vorticities ψ 1)
      (f.tags ψ 1) (f.initialTags ψ) s.u) (hTest : Tested f ψ H)
    (hBefore : exitTime s.q s.L m v<H) (hUnit : H≤1) :
    ∀ t∈Icc (exitTime s.q s.L m v) H,∀ i:Fin 4,
      CoreAt s.q s.L (v.Cpair*(2:ℝ)^(2/5:ℝ)) (m+1) (f.tags ψ 1 (m+1) i t) := by
  let te := exitTime s.q s.L m v
  let τ := tau s.q s.L (m+1)
  have hτ : 0<τ := tau_pos _ _ _
  have he : 0≤te := add_nonneg hHistory.1 (mul_nonneg hτ.le hHistory.2.1)
  have hHist := hHistory.2.2.2.2.2.2 H (he.trans_lt hBefore) hUnit hTest.1 (fun t ht j hj _=>hTest.2 t ht j hj)
  have hStage := (hHist.2.2 hBefore).1
  intro t ht i
  let z := (t-te)/τ
  have hz : z∈Icc (0:ℝ) ((H-te)/τ) :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) hτ.le⟩
  have hPhysical : time te τ z=t := by
    dsimp only [time,z]
    rw [mul_div_cancel₀ _ hτ.ne']
    ring
  have hTime : time te τ z≤1 := hPhysical.trans_le (ht.2.trans hUnit)
  have hCore := original_outgoing hq hL hC he f.p (s.u 0) hTag ψ hm hStage z hz hTime i
  change CoreAt s.q s.L (v.Cpair*(2:ℝ)^(2/5:ℝ)) (m+1) (f.tags ψ 1 (m+1) i (time te τ z)) at hCore
  rwa [hPhysical] at hCore

end EulerLean.Patch.OriginalRetainedSectionGeometry
