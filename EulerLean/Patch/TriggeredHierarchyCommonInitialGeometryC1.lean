import EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
import EulerLean.Patch.TriggeredHierarchyLowerPatchGapPrefixC1
import EulerLean.Patch.TriggeredHierarchyTopOutgoingGapsC1

/-!
# A genuine common initial geometric prefix of the triggered history

Printed21,28,30--32,41--42,69. The SAME original history supplies macro,
strict-lower source-chart and actual top outgoing prefixes internally.
Their literal minimum gives ALL-index point and ordered active-core gaps.
The gap coefficient min(1/4,ap/2) depends only on the fixed ap, not the cutoff.
This is initialization only, without a future nonexit or concentration law.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyCommonInitialGeometryC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B δ r C K a ap Rpair : ℝ} {N : ℕ} {hq : 1 < q}
    (hq3 : 3 ≤ q) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hr : 0 < r) (hrmax : r ≤ 1/64) (hC : 1 ≤ C)
    (hb : ∀ k : ℕ, B*Scales.ReferenceBox.width q L k < 1/16)
    (hEtaLower : ∀ n : Fin (N+1), (n:ℕ) < N → Scales.eta q L n < r)
    (ha : a < 0) (hK : 16 ≤ K) (hap : 0 < ap) (hap1 : ap < 1)
    (hEtaTop : Scales.eta q L N < Rpair) (hapmax : ap ≤ 1/2)
    (hRpairmax : Rpair ≤ ap/64)
    (u : ℝ → VortexState)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2 = 1)
    (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2)
    (hC0 : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR : Intrinsic.R (u 0).1 (u 0).2 = 8*K^2)
    (p : Parameters q L B N)
    (hMargin : ∀ n : ℕ, Scales.a q L n + max 2 ‖ConfigurationField.centralState (u 0).1 (u 0).2‖ *
      Scales.d q L n ≤ δ*Scales.R L n/2)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let cGap := min (1/4 : ℝ) (ap/2)
    let μ := fun (k : ℕ) (i : Fin 4) => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ k i
    let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
    0 < cGap ∧ ∃ S : ℝ, 0 < S ∧ S ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) S,
      (∀ k ≤ N,
        (∀ i, Integrable (fun x : Plane => μ k i t x • x) volume ∧
          Integrable (fun y : Plane => CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k i t) y • y) volume ∧
          center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k i t)) =
            (Scales.d q L k)⁻¹ • center (μ k i t)) ∧
        (∀ i j : Fin 4, i ≠ j → cGap*Scales.d q L k ≤ ‖center (μ k i t)-center (μ k j t)‖) ∧
        ∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane), μ k i t x ≠ 0 →
          ∀ j ∈ Finset.univ.erase i, ∀ᵐ y ∂(volume : Measure Plane), μ k j t y ≠ 0 →
            cGap*Scales.d q L k ≤ ‖x-y‖) ∧
      (∀ k ≤ N, ∀ i : Fin 4,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane))
          (3*δ*Scales.R L k/4) → μ k i t x = 0) ∧
        SourceEssentialSupport.essentialSupport (μ k i t) ⊆
          Metric.ball (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k)) ∧
      (∀ i j : Fin 4, i ≠ j → ap*Scales.d q L N ≤ ‖center (μ N i t)-center (μ N j t)‖) ∧
      (∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.ball (center (μ N i t)) (Scales.d q L N*Rpair) → μ N i t x = 0) ∧
      ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i, ∀ᵐ x ∂(volume : Measure Plane),
        μ N j t x ≠ 0 → ap*Scales.d q L N/2 ≤ ‖center (μ N i t)-x‖ := by
  dsimp only
  let cGap := min (1/4 : ℝ) (ap/2)
  let μ := fun (k : ℕ) (i : Fin 4) => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ k i
  obtain ⟨M,_,_,hMacro,hMacro1,_,hCarriers⟩ :=
    TriggeredHierarchyCommonMacroPrefixC1.common_prefix p (u 0) hq3 hL hδ hb hMargin he
  obtain ⟨Sl,hSl,hSl1,hLower⟩ :=
    TriggeredHierarchyLowerPatchGapPrefixC1.exists_prefix hr hrmax hC hb hEtaLower p (u 0) he ψ
  obtain ⟨St,hSt,hSt1,_,_,_,hTop,hTopGaps⟩ :=
    TriggeredHierarchyTopOutgoingGapsC1.exists_prefix ha hK hap hap1 hC hEtaTop hapmax hRpairmax
      u hu hfree hA hV hU hC0 hR p he ψ
  let Sm := QuietHierarchyInitialCarrier.prefixTime q L δ M N
  let S := min Sm (min Sl St)
  have hS : 0 < S := lt_min hMacro (lt_min hSl hSt)
  have hSm : S ≤ Sm := min_le_left _ _
  have hSl' : S ≤ Sl := (min_le_right _ _).trans (min_le_left _ _)
  have hSt' : S ≤ St := (min_le_right _ _).trans (min_le_right _ _)
  have hcQuarter : cGap ≤ 1/4 := min_le_left _ _
  have hcHalfap : cGap ≤ ap/2 := min_le_right _ _
  have hcHalf : cGap ≤ 1/2 := hcQuarter.trans (by norm_num)
  have hcap : cGap ≤ ap := hcHalfap.trans (half_le_self hap.le)
  refine ⟨lt_min (by norm_num) (half_pos hap),S,hS,hSm.trans hMacro1,?_⟩
  intro t ht
  have htm : t ∈ Icc (0 : ℝ) Sm := ⟨ht.1,ht.2.trans hSm⟩
  have htl : t ∈ Icc (0 : ℝ) Sl := ⟨ht.1,ht.2.trans hSl'⟩
  have htt : t ∈ Icc (0 : ℝ) St := ⟨ht.1,ht.2.trans hSt'⟩
  refine ⟨?_,?_,(hTopGaps t htt).1,(hTop t htt).2.2.2.2.2.2.2,(hTopGaps t htt).2.1⟩
  · intro k hk
    have hd : 0 ≤ Scales.d q L k := (Scales.d_pos q L k).le
    by_cases hkn : k < N
    · let n : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hk⟩
      have hh := hLower t htl n hkn
      refine ⟨hh.1,?_,?_⟩
      · intro i j hij
        exact ((mul_le_mul_of_nonneg_right hcHalf hd).trans_eq (by ring)).trans (hh.2.1 i j hij)
      · intro i
        exact (hh.2.2 i).mono (fun x hx ha j hj =>
          (hx ha j hj).mono (fun y hy hb =>
            (mul_le_mul_of_nonneg_right hcQuarter hd).trans (hy hb)))
    · have hkN : k = N := Nat.le_antisymm hk (Nat.le_of_not_gt hkn)
      subst k
      have hh := hTopGaps t htt
      refine ⟨(hTop t htt).1,?_,?_⟩
      · intro i j hij
        exact (mul_le_mul_of_nonneg_right hcap hd).trans (hh.1 i j hij)
      · intro i
        exact (hh.2.2 i).mono (fun x hx ha j hj =>
          (hx ha j hj).mono (fun y hy hb =>
            ((mul_le_mul_of_nonneg_right hcHalfap hd).trans_eq (by ring)).trans (hy hb)))
  · intro k hk i
    have hh := hCarriers ψ t htm (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (N+1)) i
    simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk] using hh

end EulerLean.Patch.TriggeredHierarchyCommonInitialGeometryC1
