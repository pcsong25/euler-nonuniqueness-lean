import EulerLean.Patch.MatchingCenteredPotentialC1
import Mathlib.Topology.Compactness.Compact

/-!
# Literal potential differences on the original moving tube

Source PDF pp.76--78: the prescribed potential is tested after subtracting
its value at an independently varying receiving base, and then its actual
spatial linear part. At each queried triple, ONE smaller closed ball
contains BOTH physical points inside the SAME original open moving tube.
The PRIMARY compact tube lemma constructs its true open time cylinder
before the fixed-cylinder matching theorem gives BOTH literal C1 tests.

No time derivative of the prescribed potential or geometric center,
incoming cylinder, chosen replacement potential, energy/transport law,
endpoint jet or quantitative estimate is assumed or concluded.
-/

noncomputable section
namespace EulerLean.Patch.MovingMatchingCenteredPotentialC1
open Set Filter Euler AdaptedRadius
open scoped Topology

theorem contDiffOn_differences {I : Set ℝ} {c : ℝ → Plane} {r : ℝ}
    (hU : IsOpen {p : ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (c p.1) r})
    {V : ℝ×Plane → Plane}
    (hV : ContDiffOn ℝ 1 V {p : ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (c p.1) r})
    (hSlice : ∀t∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball (c t) r))
    (hdiv : ∀t∈I,∀x∈Metric.ball (c t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    {P : ℝ×Plane → ℝ}
    (hP : ∀t∈I,DifferentiableOn ℝ (fun x=>P (t,x)) (Metric.ball (c t) r))
    (hmatch : ∀p : ℝ×Plane,p.1∈I→p.2∈Metric.ball (c p.1) r→
      StreamTestDerivatives.streamTest P p=V p) :
    let U := {p : ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (c p.1) r}
    let S := {p : (ℝ×Plane)×Plane | p.1∈U ∧ (p.1.1,p.2)∈U}
    ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1) S ∧
      ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>
        centeredStream (fun x=>P (p.1.1,x)) p.1.2 (p.2-p.1.2)) S := by
  let U := {p : ℝ×Plane | p.1∈I ∧ p.2∈Metric.ball (c p.1) r}
  let S := {p : (ℝ×Plane)×Plane | p.1∈U ∧ (p.1.1,p.2)∈U}
  have hAt (p : (ℝ×Plane)×Plane) (hp : p∈S) :
      ContDiffAt ℝ 1 (fun q : (ℝ×Plane)×Plane=>P (q.1.1,q.2)-P q.1) p ∧
        ContDiffAt ℝ 1 (fun q : (ℝ×Plane)×Plane=>
          centeredStream (fun x=>P (q.1.1,x)) q.1.2 (q.2-q.1.2)) p := by
    let t := p.1.1
    let b := c t
    have hx : dist p.2 b<r := hp.2.2
    have hb : dist p.1.2 b<r := hp.1.2
    obtain ⟨r₀,hmax,hr₀⟩ := exists_between (max_lt hx hb)
    have hr₀pos : 0<r₀ := (dist_nonneg.trans (le_max_left _ _)).trans_lt hmax
    have hSliceClosed : ({t}:Set ℝ) ×ˢ Metric.closedBall b r₀ ⊆ U := by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      have he : s=t := mem_singleton_iff.mp hs
      subst s
      exact ⟨hp.1.1,Metric.closedBall_subset_ball hr₀ hx⟩
    obtain ⟨J,W,hJ,_,htJ,hBW,hJW⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall b r₀) hU hSliceClosed
    have hCyl : J ×ˢ Metric.ball b r₀ ⊆ U := by
      intro q hq
      exact hJW ⟨hq.1,hBW (Metric.ball_subset_closedBall hq.2)⟩
    have hJI (s:ℝ) (hs:s∈J) : s∈I :=
      (hCyl (show (s,b)∈J ×ˢ Metric.ball b r₀ from ⟨hs,Metric.mem_ball_self hr₀pos⟩)).1
    have hC1 := MatchingCenteredPotentialC1.contDiffOn_differences hJ hr₀pos
      (hV.mono hCyl)
      (fun s hs=>(hSlice s (hJI s hs)).mono
        (fun x hx=>(hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2))
      (fun s hs x hx=>hdiv s (hJI s hs) x
        (hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2)
      (fun s hs=>(hP s (hJI s hs)).mono
        (fun x hx=>(hCyl (show (s,x)∈J ×ˢ Metric.ball b r₀ from ⟨hs,hx⟩)).2))
      (fun q hq=>hmatch q (hCyl hq).1 (hCyl hq).2)
    have hpSmall : p∈{q : (ℝ×Plane)×Plane |
        q.1.1∈J ∧ q.1.2∈Metric.ball b r₀ ∧ q.2∈Metric.ball b r₀} :=
      ⟨htJ (mem_singleton t),(le_max_right _ _).trans_lt hmax,(le_max_left _ _).trans_lt hmax⟩
    have hSmallOpen : IsOpen {q : (ℝ×Plane)×Plane |
        q.1.1∈J ∧ q.1.2∈Metric.ball b r₀ ∧ q.2∈Metric.ball b r₀} :=
      (hJ.preimage continuous_fst.fst).inter
        ((Metric.isOpen_ball.preimage continuous_fst.snd).inter
          (Metric.isOpen_ball.preimage continuous_snd))
    exact ⟨hC1.1.contDiffAt (hSmallOpen.mem_nhds hpSmall),
      hC1.2.contDiffAt (hSmallOpen.mem_nhds hpSmall)⟩
  exact ⟨fun p hp=>(hAt p hp).1.contDiffWithinAt,fun p hp=>(hAt p hp).2.contDiffWithinAt⟩

end EulerLean.Patch.MovingMatchingCenteredPotentialC1
