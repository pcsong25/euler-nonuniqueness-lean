import EulerLean.Patch.CenteredStreamMatching
import Mathlib.Topology.Compactness.Compact

/-!
# Original matching scalar C1 on the actual moving receiver tube

At each ORIGINAL parameter/spatial point, both its queried position and
receiving center lie strictly inside the same actual moving ball. One
smaller fixed closed ball contains them. The PRIMARY compact tube lemma
constructs an honest open time cylinder inside the SAME original open
receiver tube before any radial primitive or parameter derivative is used.

Actual original velocity C1, smooth spatial slices, divergence zero and
matching prescribed stream restrict to this cylinder. The already proved
centered matching identity and actual radial primitive give C1 of the
SAME literal finite-point scalar there; local openness then gives its
original C1 on the full moving parameter domain. All point streams, phase,
circulation denominator and24th power are retained. No Pe time jet, source
field extension beyond its domain, incoming cylinder, scalar regularity,
centroid derivative or quantitative moment law is assumed or concluded.
Source PDF pp.78--79, the interior scalar-testing prerequisite.
-/

noncomputable section
namespace EulerLean.Patch.MovingMatchingScalarC1
open Set Filter Euler AdaptedRadius AdaptedParameterScalar
open scoped Topology

theorem contDiffOn_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {I : Set ℝ} {β : ℝ → Plane} {r : ℝ}
    (hU : IsOpen {p:ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (β p.1) r})
    {V : ℝ×Plane → Plane}
    (hV : ContDiffOn ℝ 1 V {p:ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (β p.1) r})
    (hSlice : ∀t∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball (β t) r))
    (hdiv : ∀t∈I,∀x∈Metric.ball (β t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    {P : ℝ×Plane → ℝ}
    (hP : ∀t∈I,DifferentiableOn ℝ (fun x=>P (t,x)) (Metric.ball (β t) r))
    (hmatch : ∀p:ℝ×Plane,p.1∈I→p.2∈Metric.ball (β p.1) r→
      StreamTestDerivatives.streamTest P p=V p) :
    ContDiffOn ℝ 1 (scalar ε i P)
      (domain i {p:ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (β p.1) r}) := by
  intro p hp
  let t:=p.1.1
  let b:=β t
  have hx : dist p.2 b<r := hp.1.2
  have hb : dist (p.1.2.1 i) b<r := hp.2.1.2
  obtain ⟨r₀,hmax,hr₀⟩ := exists_between (max_lt hx hb)
  have hr₀pos : 0<r₀ := (dist_nonneg.trans (le_max_left _ _)).trans_lt hmax
  have hSliceClosed : ({t}:Set ℝ) ×ˢ Metric.closedBall b r₀ ⊆
      {p:ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (β p.1) r} := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have he : s=t := mem_singleton_iff.mp hs
    subst s
    exact ⟨hp.1.1,Metric.closedBall_subset_ball hr₀ hx⟩
  obtain ⟨J,W,hJ,_,htJ,hBW,hJW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall b r₀) hU hSliceClosed
  have hCyl : J ×ˢ Metric.ball b r₀ ⊆
      {p:ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (β p.1) r} := by
    intro q hq
    exact hJW ⟨hq.1,hBW (Metric.ball_subset_closedBall hq.2)⟩
  have hJI (s:ℝ) (hs:s∈J) : s∈I :=
    (hCyl (show (s,b)∈J ×ˢ Metric.ball b r₀ from ⟨hs,Metric.mem_ball_self hr₀pos⟩)).1
  have hC1 := CenteredStreamMatching.contDiffOn_actual_matching_scalar ε i hJ hr₀pos
    (hV.mono hCyl)
    (fun s hs=>(hSlice s (hJI s hs)).mono
      (fun x hx=>(hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2))
    (fun s hs x hx=>hdiv s (hJI s hs) x
      (hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2)
    (fun s hs=>(hP s (hJI s hs)).mono
      (fun x hx=>(hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2))
    (fun q hq=>hmatch q (hCyl hq).1 (hCyl hq).2)
  have hpSmall : p∈domain i (J ×ˢ Metric.ball b r₀) := by
    refine ⟨⟨htJ (mem_singleton t),?_⟩,⟨htJ (mem_singleton t),?_⟩,hp.2.2⟩
    · exact (le_max_left _ _).trans_lt hmax
    · exact (le_max_right _ _).trans_lt hmax
  exact (hC1.contDiffAt ((isOpen_domain i (hJ.prod Metric.isOpen_ball)).mem_nhds hpSmall)).contDiffWithinAt

end EulerLean.Patch.MovingMatchingScalarC1
