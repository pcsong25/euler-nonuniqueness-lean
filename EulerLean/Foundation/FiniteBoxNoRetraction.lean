import EulerLean.Foundation.ClassicalBrouwerCompactConvex
import EulerLean.Foundation.OutwardBoxFirstExit

/-!
# Actual no-retraction and conditional staying for the literal finite box

Source PDF p.69, Proposition 6.7's topological component. The box is
EXACTLY the existing OutwardBoxFirstExit.box; no replacement predicate,
face model or norm is introduced. Positive widths derive actual compactness,
convexity, nonemptiness, zero interior membership and negation symmetry.
The genuine finite-dimensional Brouwer theorem applied to minus an alleged
boundary retraction gives a fixed point. Negation preserves the actual
frontier, so the boundary identity forces that point to zero, contradicting
its genuine interior membership. No no-retraction certificate is supplied.

The conditional family criterion takes only the existing actual joint C0,
initial trace and genuine signed interior/right-initial face jet hypotheses.
If no path stayed on the full CLOSED horizon, closed-set continuity and
closure(Ioo)=Icc first derive an actual interior exit for every initial
parameter. Existing OutwardBoxFirstExit then CONSTRUCTS one continuous
boundary-valued exit map with the true boundary identity. No-retraction
contradicts it. There is no assumed exit time/map, selected path, max
norm derivative, no-return or future crossing premise.

Brouwer's complete analytic proof is a proved local dependency with retained
read-only LeanPDE provenance and standard axiom audit. This module imports
no private source and changes no existing module. It does NOT construct an
Euler family, prove its parameter continuity, close other bootstrap stops,
select phases or prove the exact manuscript Euler theorem. Those are
separate applications of this explicit conditional criterion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.FiniteBoxNoRetraction
open Set Filter OutwardBoxFirstExit
open scoped Topology
variable {J : Type*} [Fintype J]

private theorem box_properties {b : J → ℝ} (hb : ∀ i, 0 < b i) :
    (box b).Nonempty ∧ IsCompact (box b) ∧ Convex ℝ (box b) ∧ (0:J→ℝ)∈interior (box b) := by
  have he : box b=Set.pi Set.univ (fun i => Icc (-b i) (b i)) := by
    ext y
    simp only [box,mem_ofPred_eq,mem_univ_pi,mem_Icc,abs_le]
  refine ⟨⟨0,fun i => by simpa only [Pi.zero_apply,abs_zero] using (hb i).le⟩,?_,?_,?_⟩
  · rw [he]
    exact isCompact_univ_pi (fun i => isCompact_Icc)
  · rw [he]
    exact convex_pi (fun i _ => convex_Icc (-b i) (b i))
  · rw [he,interior_pi_set Set.finite_univ]
    simp only [mem_univ_pi,interior_Icc,mem_Ioo,Pi.zero_apply]
    exact fun i => ⟨neg_lt_zero.mpr (hb i),hb i⟩

theorem not_retraction {b : J → ℝ} (hb : ∀ i, 0 < b i)
    (r : C(box b,frontier (box b)))
    (hId : ∀ x : box b, x.1∈frontier (box b) → (r x:J→ℝ)=x.1) : False := by
  classical
  obtain ⟨hne,hCompact,hConvex,hZero⟩ := box_properties hb
  have hNeg {y:J→ℝ} (hy:y∈box b) : -y∈box b := by
    intro i
    simpa only [Pi.neg_apply,abs_neg] using hy i
  have hPre : (Homeomorph.neg (J→ℝ)) ⁻¹' box b=box b := by
    ext y
    change (∀ i,|(-y) i|≤b i) ↔ ∀ i,|y i|≤b i
    simp only [Pi.neg_apply,abs_neg]
  let T : C(box b,box b) :=
    ⟨fun x => ⟨-(r x:J→ℝ),hNeg (hCompact.isClosed.frontier_subset (r x).2)⟩,
      r.continuous.subtype_val.neg.subtype_mk _⟩
  obtain ⟨x,hx⟩ := ClassicalBrouwerCompactConvex.exists_isFixedPt_of_isCompact_convex_finiteDimensional
    hne hCompact hConvex T
  have he : -(r x:J→ℝ)=x.1 := congrArg Subtype.val hx
  have hFront : -(r x:J→ℝ)∈frontier (box b) := by
    change (r x:J→ℝ)∈(Homeomorph.neg (J→ℝ)) ⁻¹' frontier (box b)
    rw [(Homeomorph.neg (J→ℝ)).preimage_frontier,hPre]
    exact (r x).2
  rw [he] at hFront
  rw [hId x hFront] at he
  have hxZero : (x:J→ℝ)=0 := by
    ext i
    change x.1 i=0
    have hi := congrFun he i
    change -x.1 i=x.1 i at hi
    linarith only [hi]
  rw [hxZero] at hFront
  exact ((mem_interior_iff_notMem_frontier (interior_subset hZero)).mp hZero) hFront

theorem exists_stays [Nonempty J] {b : J → ℝ} (hb : ∀ i, 0 < b i)
    {T : ℝ} (hT : 0 < T) (U : box b → ℝ → J → ℝ)
    (hU : Continuous (fun z : box b × Icc (0:ℝ) T => U z.1 z.2))
    (hInit : ∀ x : box b, U x 0=x.1)
    (hFace : ∀ (x : box b) (t : ℝ), t∈Ioo (0:ℝ) T →
      (∀ s∈Icc (0:ℝ) t,U x s∈box b) →
      ∀ (i:J) (sign:ℝ), (sign=1 ∨ sign=-1) → U x t i=sign*b i →
      ∃ v:ℝ,HasDerivAt (fun s => U x s i) v t ∧ 0<sign*v)
    (hInitialFace : ∀ (x:box b) (i:J) (sign:ℝ),
      (sign=1 ∨ sign=-1) → x.1 i=sign*b i →
      ∃ v:ℝ,HasDerivWithinAt (fun s => U x s i) v (Ici 0) 0 ∧ 0<sign*v) :
    ∃ x : box b, ∀ t∈Icc (0:ℝ) T,U x t∈box b := by
  classical
  by_contra hNo
  push Not at hNo
  have hClosed : IsClosed (box b) := (box_properties hb).2.1.isClosed
  have hLeave (x : box b) : ∃ t∈Ioo (0:ℝ) T,U x t∉box b := by
    by_contra h
    push Not at h
    have hPath : ContinuousOn (U x) (Icc (0:ℝ) T) :=
      continuousOn_iff_continuous_domRestrict.mpr (hU.comp (continuous_const.prodMk continuous_id))
    have hSet : IsClosed {t∈Icc (0:ℝ) T | U x t∈box b} :=
      hPath.preimage_isClosed_of_isClosed isClosed_Icc hClosed
    have hSub : Ioo (0:ℝ) T⊆{t∈Icc (0:ℝ) T | U x t∈box b} :=
      fun t ht => ⟨Ioo_subset_Icc_self ht,h t ht⟩
    obtain ⟨t,ht,hBad⟩ := hNo x
    exact hBad ((closure_minimal hSub hSet) (by simpa only [closure_Ioo hT.ne] using ht)).2
  obtain ⟨tau,_hTau,hContact,_hShort,hExit,hId⟩ :=
    OutwardBoxFirstExit.exists_exit_map hb hT U hU hInit hFace hInitialFace hLeave
  let r : C(box b,frontier (box b)) :=
    ⟨fun x => ⟨U x (tau x),(hContact x).2.1⟩,hExit.subtype_mk _⟩
  exact not_retraction hb r (fun x hx => (hId x hx).2)

end EulerLean.FiniteBoxNoRetraction
