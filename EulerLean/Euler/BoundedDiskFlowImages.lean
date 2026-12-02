import EulerLean.Euler.BoundedDataFlowContinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff continuity of actual transported closed disks

Source PDF67–68, the geometric flow-image step of Corollary6.6. The real
canonical forward maps come from actual bounded-data Euler evolutions.
Their uniform convergence is DERIVED from the initial L1/Lq convergence
and genuine common L1/L-infinity bound. The disk centers converge and its
radius is fixed. No convergence of transported sets is an input.

A compact-target uniform-continuity argument compares the same relative
label in the two translated initial disks. Explicit points in BOTH actual
images bound their Hausdorff distance uniformly in physical time. This is
valid even for an empty disk of negative radius; the intended positive
radii have the actual nonempty compact images under the continuous maps.
The helpers are elementary metric lemmas, discharged by actual_images.

Only the actual transported CLOSED disk images are compared here. Exact
identification with a tagged density's essential support needs its genuine
initial disk support and exact transport; those are separate obligations.
No arbitrary stored RLF representative, density value on a null set,
tagged moment, centroid derivative or crossing continuity is assumed.
-/

noncomputable section
namespace EulerLean.Euler.BoundedDiskFlowImages
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

lemma image_distance_le {f g : Plane → Plane} {a b : Plane} {r ε : ℝ} (hε : 0≤ε)
    (h : ∀z∈closedBall (0:Plane) r,dist (f (a+z)) (g (b+z))≤ε) :
    hausdorffDist (f '' closedBall a r) (g '' closedBall b r)≤ε := by
  apply hausdorffDist_le_of_mem_dist hε
  · rintro _ ⟨x,hx,rfl⟩
    have hz : x-a∈closedBall (0:Plane) r := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
    refine ⟨g (b+(x-a)),⟨b+(x-a),?_,rfl⟩,?_⟩
    · simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    · simpa only [add_sub_cancel] using h (x-a) hz
  · rintro _ ⟨x,hx,rfl⟩
    have hz : x-b∈closedBall (0:Plane) r := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
    refine ⟨f (a+(x-b)),⟨a+(x-b),?_,rfl⟩,?_⟩
    · simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    · simpa only [add_sub_cancel,dist_comm] using h (x-b) hz

lemma uniform_images {Time : Type*} [MetricSpace Time] [CompactSpace Time]
    {F : ℕ → Time → Plane → Plane} {G : Time → Plane → Plane}
    (hG : Continuous (Function.uncurry G))
    (hF : TendstoUniformly (fun n (p:Time×Plane)↦F n p.1 p.2)
      (Function.uncurry G) atTop)
    {cn : ℕ → Plane} {c : Plane} (hc : Tendsto cn atTop (𝓝 c)) {r : ℝ} :
    TendstoUniformly (fun n t↦hausdorffDist (F n t '' closedBall (cn n) r)
      (G t '' closedBall c r)) (fun _↦0) atTop := by
  have hcomp : IsCompact ((univ:Set Time) ×ˢ closedBall c (r+1)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hUC := hcomp.uniformContinuousOn_of_continuous hG.continuousOn
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/4) (by positivity)
  have hcn := hc.eventually (ball_mem_nhds c (lt_min hδ (by norm_num : (0:ℝ)<1)))
  filter_upwards [(Metric.tendstoUniformly_iff.mp hF) (ε/4) (by positivity),hcn] with n hn hnear
  intro t
  have hnearδ : dist (cn n) c<δ := (mem_ball.mp hnear).trans_le (min_le_left _ _)
  have hnear1 : dist (cn n) c<1 := (mem_ball.mp hnear).trans_le (min_le_right _ _)
  have hb : hausdorffDist (F n t '' closedBall (cn n) r) (G t '' closedBall c r)≤ε/2 := by
    apply image_distance_le (by positivity)
    intro z hz
    have hz' : ‖z‖≤r := by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
    have hcz : c+z∈closedBall c (r+1) := by
      simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using (hz'.trans (by linarith : r≤r+1))
    have hnz : cn n+z∈closedBall c (r+1) := by
      rw [mem_closedBall,dist_eq_norm]
      have he : cn n+z-c=(cn n-c)+z := by abel
      rw [he]
      exact (norm_add_le _ _).trans (by simpa only [←dist_eq_norm,add_comm] using (add_le_add hnear1.le hz'))
    have hg : dist (G t (cn n+z)) (G t (c+z))<ε/4 := by
      apply hclose (t,cn n+z) ⟨mem_univ _,hnz⟩ (t,c+z) ⟨mem_univ _,hcz⟩
      simpa only [dist_prod_same_left,dist_add_right] using hnearδ
    have hf := hn (t,cn n+z)
    have hh := (dist_triangle (F n t (cn n+z)) (G t (cn n+z)) (G t (c+z))).trans_lt
      (add_lt_add (by simpa only [Function.uncurry_apply_pair,dist_comm] using hf) hg)
    exact hh.le.trans_eq (by ring)
  rw [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg hausdorffDist_nonneg]
  exact hb.trans_lt (by linarith)

theorem actual_images {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:Compactness.InitialLpConvergence data ν 1 le_rfl)
    (hInitq:Compactness.InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn:ℕ→Plane} {c:Plane} (hc:Tendsto cn atTop (𝓝 c)) (r:ℝ) :
    TendstoUniformlyOn (fun n t↦hausdorffDist
      (CanonicalRegularFlow.forward (e n).vorticity t '' closedBall (cn n) r)
      (CanonicalRegularFlow.forward target.vorticity t '' closedBall c r))
      (fun _↦0) atTop (Icc (0:ℝ) 1) := by
  have hmaps := (BoundedDataFlowContinuity.forward_inverse_of_twoTime
    (BoundedDataFlowContinuity.twoTime hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq)).1
  let Time := Icc (0:ℝ) 1
  have hu : TendstoUniformly
      (fun n (p:Time×Plane)↦CanonicalRegularFlow.forward (e n).vorticity p.1 p.2)
      (fun p↦CanonicalRegularFlow.forward target.vorticity p.1 p.2) atTop := by
    rw [←tendstoUniformlyOn_univ]
    exact (hmaps.comp (fun p:Time×Plane↦((p.1:ℝ),p.2))).mono
      (fun p _↦⟨p.1.property,mem_univ _⟩)
  have h3 : StrongLpPath target.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using target.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq target.vorticity_lp
  have hnorm := EvolutionCanonicalFlow.norm_bounds target hInit1.limit_memLp hνTop
  have hj := (continuous_canonical_forward_inverse target.vorticity_l1 h3
    (fun t ht↦(hnorm t ht).1) (fun t ht↦(hnorm t ht).2.le)).1
  have hh := uniform_images
    (F:=fun n (t:Time) x↦CanonicalRegularFlow.forward (e n).vorticity t x)
    (G:=fun (t:Time) x↦CanonicalRegularFlow.forward target.vorticity t x) hj hu hc (r:=r)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hh) ε hε] with n hn
  intro t ht
  exact hn (⟨t,ht⟩:Time)

end EulerLean.Euler.BoundedDiskFlowImages
