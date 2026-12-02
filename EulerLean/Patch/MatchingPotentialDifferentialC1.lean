import EulerLean.Patch.MatchingCenteredPotentialC1
import EulerLean.Patch.AdaptedTimeDerivative

/-!
# The true material differential of the original potential difference

Source PDF pp.76--77. Spatial matching identifies ORIGINAL potential
value differences on a genuine neighborhood before differentiating.
The actual radial primitive has proved joint C1, so its actual full
Frechet derivative gives the literal difference's true differential,
including the independent moving-base direction. No raw time derivative
of the prescribed potential, assigned jet or energy law is used.
-/

noncomputable section
namespace EulerLean.Patch.MatchingPotentialDifferentialC1
open Set Filter Euler AdaptedTimeDerivative
open scoped Topology

theorem fderiv_difference_apply {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0<r) {V : ℝ×Plane → Plane}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hSlice : ∀t∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball b r))
    (hdiv : ∀t∈I,∀x∈Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    {P : ℝ×Plane → ℝ}
    (hP : ∀t∈I,DifferentiableOn ℝ (fun x=>P (t,x)) (Metric.ball b r))
    (hmatch : ∀p∈I ×ˢ Metric.ball b r,StreamTestDerivatives.streamTest P p=V p)
    {t : ℝ} {c x : Plane} (ht : t∈I) (hc : c∈Metric.ball b r) (hx : x∈Metric.ball b r)
    (c' v : Plane) :
    fderiv ℝ (fun p : (ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1) ((t,c),x) ((1,c'),v)=
      materialScalar (ParametricStreamFunction.stream V b) t v x-
        materialScalar (ParametricStreamFunction.stream V b) t c' c := by
  let Q := ParametricStreamFunction.stream V b
  let S := {p : (ℝ×Plane)×Plane | p.1.1∈I ∧ p.1.2∈Metric.ball b r ∧ p.2∈Metric.ball b r}
  have hS : IsOpen S := (hI.preimage continuous_fst.fst).inter
    ((Metric.isOpen_ball.preimage continuous_fst.snd).inter (Metric.isOpen_ball.preimage continuous_snd))
  have hQ := CenteredLocalStreamC1.contDiffOn_stream hI hr hV
  have hQD (s:ℝ) (hs:s∈I) : DifferentiableOn ℝ (fun z=>Q (s,z)) (Metric.ball b r) :=
    ((LocalStreamSpatialContinuity.spatial_properties hr hSlice hdiv).1 s hs).differentiableOn (by simp)
  have hMatch (s:ℝ) (hs:s∈I) (z:Plane) (hz:z∈Metric.ball b r) :
      perp (gradient (fun y=>P (s,y)) z)=perp (gradient (fun y=>Q (s,y)) z) :=
    (hmatch (s,z) ⟨hs,hz⟩).trans
      (AdaptedVelocityStream.perp_gradient_stream (V:=fun y=>V (s,y))
        (b:=b) (x:=z) hr (hSlice s hs) (hdiv s hs) hz).symm
  have heq : (fun p : (ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1)=ᶠ[𝓝 ((t,c),x)]
      (fun p : (ℝ×Plane)×Plane=>Q (p.1.1,p.2)-Q p.1) := by
    filter_upwards [hS.mem_nhds (show ((t,c),x)∈S from ⟨ht,hc,hx⟩)] with p hp
    exact MatchingCenteredPotentialC1.difference_eq_of_matching Metric.isOpen_ball
      (convex_ball b r).isPreconnected (hP p.1.1 hp.1) (hQD p.1.1 hp.1)
      (hMatch p.1.1 hp.1) hp.2.1 hp.2.2
  have hqx := (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds
    (show (t,x)∈I ×ˢ Metric.ball b r from ⟨ht,hx⟩))).differentiableAt (by norm_num)
  have hqc := (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds
    (show (t,c)∈I ×ˢ Metric.ball b r from ⟨ht,hc⟩))).differentiableAt (by norm_num)
  let L : ((ℝ×Plane)×Plane) →L[ℝ] (ℝ×Plane) :=
    ((ContinuousLinearMap.fst ℝ ℝ Plane).comp
      (ContinuousLinearMap.fst ℝ (ℝ×Plane) Plane)).prod
      (ContinuousLinearMap.snd ℝ (ℝ×Plane) Plane)
  let B : ((ℝ×Plane)×Plane) →L[ℝ] (ℝ×Plane) := ContinuousLinearMap.fst ℝ (ℝ×Plane) Plane
  have hX := hqx.hasFDerivAt.comp ((t,c),x) L.hasFDerivAt
  have hB := hqc.hasFDerivAt.comp ((t,c),x) B.hasFDerivAt
  have hD := (hX.sub hB).congr_of_eventuallyEq heq
  rw [hD.fderiv]
  rfl

end EulerLean.Patch.MatchingPotentialDifferentialC1
