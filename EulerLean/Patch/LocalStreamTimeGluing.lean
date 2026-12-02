import EulerLean.Patch.LocalStreamExtension
import EulerLean.Patch.AdaptedRadius

/-!
# Genuine gluing of fixed-base local streams by weights in time

The primitive at each fixed base is the actual radial integral of the
original field. Genuine spatial divergence zero supplies its derivative.
Finite smooth weights depend ONLY on time, so their sum-one identity
preserves the spatial stream equation. The explicit open domain discards
inactive time weights and requires every active radial domain. Moving
centers need not be differentiable for this local construction.
-/

noncomputable section
namespace EulerLean.Patch.LocalStreamTimeGluing

open Set Filter Euler Euler.LocalStreamFunction AdaptedTimeDerivative
open scoped Topology

def domain {α : Type*} (s : Finset α) (χ : α → ℝ → ℝ) (I : α → Set ℝ)
    (b : α → Plane) (r : α → ℝ) : Set SpaceTime :=
  {p | ∀ a ∈ s, p.1 ∉ tsupport (χ a) ∨ p ∈ I a ×ˢ Metric.ball (b a) (r a)}

def primitive {α : Type*} (s : Finset α) (χ : α → ℝ → ℝ) (b : α → Plane)
    (V : SpaceTime → Plane) (p : SpaceTime) : ℝ :=
  ∑ a ∈ s, χ a p.1 * ParametricStreamFunction.stream V (b a) p

theorem isOpen_domain {α : Type*} (s : Finset α) (χ : α → ℝ → ℝ)
    (I : α → Set ℝ) (b : α → Plane) (r : α → ℝ) (hI : ∀ a ∈ s, IsOpen (I a)) :
    IsOpen (domain s χ I b r) := by
  classical
  have ho (a : α) (ha : a ∈ s) : IsOpen
      ({p : SpaceTime | p.1 ∉ tsupport (χ a)} ∪ (I a ×ˢ Metric.ball (b a) (r a))) :=
    ((isClosed_tsupport (χ a)).isOpen_compl.preimage continuous_fst).union
      ((hI a ha).prod Metric.isOpen_ball)
  convert isOpen_biInter_finset ho using 1
  ext p
  simp only [domain, mem_ofPred_eq, mem_iInter, mem_union]

/-- The ORIGINAL field's local smoothness and actual zero divergence
prove the derivative of its fixed-base radial integral, including the base. -/
theorem perp_gradient_local_stream {V : SpaceTime → Plane} {I : Set ℝ} {b x : Plane} {r t : ℝ}
    (hr : 0 < r) (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hdiv : ∀ s ∈ I, ∀ z ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (s, y)) z).toLinearMap = 0)
    (ht : t ∈ I) (hx : x ∈ Metric.ball b r) :
    perp (gradient (fun z => ParametricStreamFunction.stream V b (t, z)) x) = V (t, x) := by
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Plane => V (t, z)) (Metric.ball b r) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨ht, hz⟩)
  have hDV (z : Plane) (hz : z ∈ Metric.ball b r) :
      HasFDerivAt (fun y => V (t, y)) (fderiv ℝ (fun y => V (t, y)) z) z :=
    ((hslice.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hd := hasFDerivAt_stream (V := fun z => V (t, z)) (DV := fun z => fderiv ℝ (fun y => V (t, y)) z)
    hr hDV (hdiv t ht) hx
  have hg : gradient (fun z => ParametricStreamFunction.stream V b (t, z)) x = -perp (V (t, x)) :=
    (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  rw [hg, perp_neg, perp_perp, neg_neg]

theorem contDiffAt_weighted_stream {V : SpaceTime → Plane} {χ : ℝ → ℝ} {I : Set ℝ}
    {b : Plane} {r : ℝ} {p : SpaceTime}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hI : IsOpen I) (hr : 0 < r)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (I ×ˢ Metric.ball b r))
    (hp : p.1 ∉ tsupport χ ∨ p ∈ I ×ˢ Metric.ball b r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : SpaceTime => χ q.1 * ParametricStreamFunction.stream V b q) p := by
  rcases hp with hz | hin
  · have he : (fun q : SpaceTime => χ q.1 * ParametricStreamFunction.stream V b q) =ᶠ[𝓝 p]
        fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto continuous_fst.continuousAt] with q hq
      change χ q.1 = 0 at hq
      rw [hq, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (hχ.contDiffAt.comp p contDiffAt_fst).mul
      (LocalStreamExtension.contDiffAt_stream hI hr hV hin.1 hin.2)

theorem contDiffOn_primitive {α : Type*} (s : Finset α) (χ : α → ℝ → ℝ)
    (I : α → Set ℝ) (b : α → Plane) (r : α → ℝ) {V : SpaceTime → Plane}
    (hχ : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (χ a)) (hI : ∀ a ∈ s, IsOpen (I a))
    (hr : ∀ a ∈ s, 0 < r a)
    (hV : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) V (I a ×ˢ Metric.ball (b a) (r a))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (primitive s χ b V) (domain s χ I b r) := by
  intro p hp
  exact (ContDiffAt.sum fun a ha => contDiffAt_weighted_stream
    (hχ a ha) (hI a ha) (hr a ha) (hV a ha) (hp a ha)).contDiffWithinAt

/-- An actual time partition of unity glues the genuine local radial
primitives into a local stream of the ORIGINAL field. -/
theorem perp_gradient_primitive {α : Type*} (s : Finset α) (χ : α → ℝ → ℝ)
    (I : α → Set ℝ) (b : α → Plane) (r : α → ℝ) {V : SpaceTime → Plane}
    (hχ : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (χ a)) (hI : ∀ a ∈ s, IsOpen (I a))
    (hr : ∀ a ∈ s, 0 < r a)
    (hV : ∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) V (I a ×ˢ Metric.ball (b a) (r a)))
    (hdiv : ∀ a ∈ s, ∀ t ∈ I a, ∀ x ∈ Metric.ball (b a) (r a),
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    {p : SpaceTime} (hp : p ∈ domain s χ I b r) (hsum : ∑ a ∈ s, χ a p.1 = 1) :
    perp (gradient (fun x => primitive s χ b V (p.1, x)) p.2) = V p := by
  have hdiff (a : α) (ha : a ∈ s) : DifferentiableAt ℝ
      (fun x => χ a p.1 * ParametricStreamFunction.stream V (b a) (p.1, x)) p.2 :=
    ((contDiffAt_weighted_stream (hχ a ha) (hI a ha) (hr a ha) (hV a ha) (hp a ha)).comp p.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hterm (a : α) (ha : a ∈ s) :
      perp (gradient (fun x => χ a p.1 * ParametricStreamFunction.stream V (b a) (p.1, x)) p.2) =
        χ a p.1 • V p := by
    rcases hp a ha with hz | hin
    · have hh : χ a p.1 = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [hh, zero_mul, zero_smul]
      change perp (gradient (Function.const Plane (0 : ℝ)) p.2) = 0
      rw [gradient_const, perp_zero]
    · have hs : DifferentiableAt ℝ (fun x => ParametricStreamFunction.stream V (b a) (p.1, x)) p.2 :=
        ((LocalStreamExtension.contDiffAt_stream (hI a ha) (hr a ha) (hV a ha) hin.1 hin.2).comp p.2
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      rw [AdaptedRadius.gradient_const_mul_eq hs, AdaptedRadius.perp_smul,
        perp_gradient_local_stream (hr a ha) (hV a ha) (hdiv a ha) hin.1 hin.2]
  change perp (gradient (fun x => ∑ a ∈ s, χ a p.1 * ParametricStreamFunction.stream V (b a) (p.1, x)) p.2) = _
  rw [AdaptedRadius.gradient_sum_eq hdiff, AdaptedRadius.perp_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hsum, one_smul]

end EulerLean.Patch.LocalStreamTimeGluing
