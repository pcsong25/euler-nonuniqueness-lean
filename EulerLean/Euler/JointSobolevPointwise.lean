import EulerLean.Foundation.PlaneMaximalJoint
import EulerLean.Euler.SobolevFlowPullback

/-!
# Actual joint Sobolev pointwise density and common-null two-map pullback

Source PDF p.66 needs both a genuine maximal-gradient Lq bound and joint
measurability before Fubini along two flows. Starting with an actual jointly
AE-measurable weak Jacobian J and true per-time Lq membership, q>1, the actual
countable dyadic maximal construction gives ONE jointly measurable nonnegative
G with genuine finite Lq norm bounded by Cq times the norm of J.

The proved RAW all-ball<=4*dyadic comparison and actual finite-value guards
replace the rough pointwise constant8 by32. Measurable null supersets and their
actual null union give ONE spatial null set before BOTH points at each good
time. Neither G measurability, a chosen spatial exceptional set nor the
pointwise Sobolev inequality is assumed.

The second theorem supplies every maximal-density and pointwise premise of
the actual two-map skew-measure-preserving/Fubini proof. Consequently ONE
common conull set of labels works before a.e. time. Only genuine joint field
and weak-Jacobian measurability, actual weak derivative tests and finite Lq
slice membership, plus jointly measurable individually measure-preserving
maps, are supplied. The velocity may be in L-infinity; no velocity Lq/L2 or
gradient global L1 hypothesis is introduced. Actual ODEs, path-cost L1,
Sobolev flow existence and inverse-flow convergence remain separate.
-/

noncomputable section
namespace EulerLean.Euler.JointSobolevPointwise
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- One actual joint maximal density is constructed from joint weak-Jacobian data. -/
theorem exists_joint_bound {u : A → Plane → Plane} {J : A → Plane → Plane →L[ℝ] Plane}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hJm : AEStronglyMeasurable (Function.uncurry J) (μ.prod volume))
    (hweak : ∀ᵐ t ∂μ, CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂μ, MemLp (u t) p volume)
    (hJq : ∀ᵐ t ∂μ, MemLp (J t) (ENNReal.ofReal q) volume) :
    ∃ G : A → Plane → ℝ, Measurable (Function.uncurry G) ∧ (∀ t x, 0 ≤ G t x) ∧
      ∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ≤ PlaneMaximal.normConstant q *
          (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∧
        ∃ s : Set Plane, MeasurableSet s ∧ volume s = 0 ∧
          ∀ x ∉ s, ∀ y ∉ s,
            ‖u t x - u t y‖ ≤ 32 * ‖x - y‖ * (G t x + G t y) := by
  let f : A × Plane → ℝ≥0∞ := fun p ↦ ‖J p.1 p.2‖ₑ
  have hf : AEMeasurable f (μ.prod volume) := hJm.enorm
  have hqf : ∀ᵐ t ∂μ, MemLp (fun z ↦ f (t, z)) (ENNReal.ofReal q) volume :=
    hJq.mono fun _ ht ↦ ht.enorm
  obtain ⟨G, hGm, hGpos, hGt⟩ := PlaneMaximal.exists_joint_realDyadic hf hq hqf
  refine ⟨fun t x ↦ G (t, x), hGm, fun t x ↦ hGpos (t, x), ?_⟩
  filter_upwards [hweak, hup, hJq, hGt] with t hwt hut hJt hgt
  refine ⟨hgt.2.2.1, ?_, ?_⟩
  · simpa only [f, eLpNorm_enorm] using hgt.2.2.2
  · obtain ⟨s, hsm, hs, hbase⟩ :=
      RoughSobolevPointwise.exists_null_pointwise_weak_gradient hwt hp hut hq hJt
    have hdom : ∀ᵐ x, PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) x ≤ 4 * G (t, x) := by
      filter_upwards [PlaneMaximal.ae_realCentered_le_four_mul_realDyadic hq hJt.enorm] with x hx
      rw [hgt.2.1 x]
      exact hx
    obtain ⟨d, hsub, hdm, hd⟩ := exists_measurable_superset_of_null (ae_iff.mp hdom)
    refine ⟨s ∪ d, hsm.union hdm, measure_union_null hs hd, ?_⟩
    intro x hx y hy
    have hxs : x ∉ s := fun h ↦ hx (Or.inl h)
    have hys : y ∉ s := fun h ↦ hy (Or.inl h)
    have hxd : x ∉ d := fun h ↦ hx (Or.inr h)
    have hyd : y ∉ d := fun h ↦ hy (Or.inr h)
    have hxdom : PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) x ≤ 4 * G (t, x) := by
      by_contra hn
      exact hxd (hsub hn)
    have hydom : PlaneMaximal.realCentered (fun z ↦ ‖J t z‖ₑ) y ≤ 4 * G (t, y) := by
      by_contra hn
      exact hyd (hsub hn)
    calc
      _ ≤ _ := hbase x hxs y hys
      _ ≤ 8 * ‖x - y‖ * (4 * G (t, x) + 4 * G (t, y)) :=
        mul_le_mul_of_nonneg_left (add_le_add hxdom hydom) (by positivity)
      _ = _ := by ring

/-- All maximal-density measurability and spatial inequalities are DISCHARGED from actual
joint weak-Jacobian data before the two-map common-conull-label Fubini transfer. -/
theorem exists_joint_bound_along_maps [SFinite μ]
    {u : A → Plane → Plane} {J : A → Plane → Plane →L[ℝ] Plane}
    {X Y : A → Plane → Plane} {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod volume))
    (hJm : AEStronglyMeasurable (Function.uncurry J) (μ.prod volume))
    (hweak : ∀ᵐ t ∂μ, CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂μ, MemLp (u t) p volume)
    (hJq : ∀ᵐ t ∂μ, MemLp (J t) (ENNReal.ofReal q) volume)
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂μ, MeasurePreserving (Y t) volume volume) :
    ∃ G : A → Plane → ℝ, Measurable (Function.uncurry G) ∧ (∀ t x, 0 ≤ G t x) ∧
      (∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ≤ PlaneMaximal.normConstant q *
          (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ∧
      ∀ᵐ a, ∀ᵐ t ∂μ,
        ‖u t (X t a) - u t (Y t a)‖ ≤
          32 * ‖X t a - Y t a‖ * (G t (X t a) + G t (Y t a)) := by
  obtain ⟨G, hGm, hG0, hGt⟩ := exists_joint_bound hp hq hJm hweak hup hJq
  refine ⟨G, hGm, hG0, hGt.mono (fun _ ht ↦ ⟨ht.1, ht.2.1⟩), ?_⟩
  exact SobolevFlowPullback.ae_pointwise_bound_along_maps hu hGm.aestronglyMeasurable
    hXm hYm hX hY (hGt.mono fun _ ht ↦ ht.2.2)

end EulerLean.Euler.JointSobolevPointwise
