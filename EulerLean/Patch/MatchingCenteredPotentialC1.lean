import EulerLean.Patch.CenteredStreamMatching
import EulerLean.Patch.CenteredLocalStreamC1
import EulerLean.Patch.LocalStreamSpatialContinuity

/-!
# Literal matching potential differences with a variable center

Source PDF pp.76--78: subtracting the original potential at the actual
center removes its arbitrary pure-time gauge. The actual radial primitive
and the genuine spatial Poincare identity prove C1 of BOTH the literal
potential difference and its constant/linear-subtracted remainder, with
the center retained as an independent physical parameter. The original
prescribed scalar needs only spatial differentiability, and the actual
velocity only joint C1 and smooth divergence-free spatial slices.

No time derivative of the prescribed scalar, moving-center jet, assigned
potential, energy law, concentration or rate estimate is supplied or
inferred. These are local actual test regularity prerequisites.
-/

noncomputable section
namespace EulerLean.Patch.MatchingCenteredPotentialC1
open Set Filter Euler AdaptedRadius
open scoped Topology

theorem difference_eq_of_matching {P Q : Plane → ℝ} {S : Set Plane}
    (hS : IsOpen S) (hc : IsPreconnected S)
    (hP : DifferentiableOn ℝ P S) (hQ : DifferentiableOn ℝ Q S)
    (hV : ∀ x∈S,perp (gradient P x)=perp (gradient Q x))
    {b x : Plane} (hb : b∈S) (hx : x∈S) : P x-P b=Q x-Q b := by
  have he : EqOn (fun y=>P y-P b) (fun y=>Q y-Q b) S :=
    hS.eqOn_of_fderiv_eq hc (hP.sub_const _) (hQ.sub_const _)
      (fun y hy=>by simpa only [fderiv_sub_const] using
        CenteredStreamMatching.fderiv_eq_of_perp_gradient_eq (hV y hy)) hb (by simp)
  exact he hx

theorem contDiffOn_differences {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0<r) {V : ℝ×Plane → Plane}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hSlice : ∀t∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball b r))
    (hdiv : ∀t∈I,∀x∈Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    {P : ℝ×Plane → ℝ}
    (hP : ∀t∈I,DifferentiableOn ℝ (fun x=>P (t,x)) (Metric.ball b r))
    (hmatch : ∀p∈I ×ˢ Metric.ball b r,StreamTestDerivatives.streamTest P p=V p) :
    let S := {p : (ℝ×Plane)×Plane | p.1.1∈I ∧ p.1.2∈Metric.ball b r ∧ p.2∈Metric.ball b r}
    ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1) S ∧
      ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>
        centeredStream (fun x=>P (p.1.1,x)) p.1.2 (p.2-p.1.2)) S := by
  let Q := ParametricStreamFunction.stream V b
  let S := {p : (ℝ×Plane)×Plane | p.1.1∈I ∧ p.1.2∈Metric.ball b r ∧ p.2∈Metric.ball b r}
  have hQ := CenteredLocalStreamC1.contDiffOn_stream hI hr hV
  have hD := LocalStreamSpatialContinuity.spatial_properties hr hSlice hdiv
  have hG : ContDiffOn ℝ 1 (fun p : ℝ×Plane=>fderiv ℝ (fun x=>Q (p.1,x)) p.2)
      (I ×ˢ Metric.ball b r) :=
    (LocalStreamFunction.formMap.contDiff.comp_contDiffOn hV).congr
      (fun p hp=>(hD.2 p hp).1)
  have hQDiff : ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>Q (p.1.1,p.2)-Q p.1) S := by
    intro p hp
    have hpx : (p.1.1,p.2) ∈ I ×ˢ Metric.ball b r := ⟨hp.1,hp.2.2⟩
    have hpb : p.1 ∈ I ×ˢ Metric.ball b r := ⟨hp.1,hp.2.1⟩
    have hX : ContDiffAt ℝ 1 (fun q : (ℝ×Plane)×Plane=>Q (q.1.1,q.2)) p :=
      (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds hpx)).comp p
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hB : ContDiffAt ℝ 1 (fun q : (ℝ×Plane)×Plane=>Q q.1) p :=
      (hQ.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds hpb)).comp p contDiffAt_fst
    exact (hX.sub hB).contDiffWithinAt
  have hQCent : ContDiffOn ℝ 1 (fun p : (ℝ×Plane)×Plane=>
      centeredStream (fun x=>Q (p.1.1,x)) p.1.2 (p.2-p.1.2)) S := by
    intro p hp
    have hDiff := hQDiff.contDiffAt
      ((hI.preimage (continuous_fst.fst)).inter
        ((Metric.isOpen_ball.preimage continuous_fst.snd).inter
          (Metric.isOpen_ball.preimage continuous_snd)) |>.mem_nhds hp)
    have hpb : p.1 ∈ I ×ˢ Metric.ball b r := ⟨hp.1,hp.2.1⟩
    have hBase : ContDiffAt ℝ 1 (fun q : (ℝ×Plane)×Plane=>
        fderiv ℝ (fun x=>Q (q.1.1,x)) q.1.2) p :=
      (hG.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds hpb)).comp p contDiffAt_fst
    have hJet := hBase.clm_apply (contDiffAt_snd.sub contDiffAt_fst.snd)
    have hh := hDiff.sub hJet
    simpa only [centeredStream,add_sub_cancel,Function.comp_apply] using hh.contDiffWithinAt
  have hMatch (t : ℝ) (ht : t∈I) (x : Plane) (hx : x∈Metric.ball b r) :
      perp (gradient (fun z=>P (t,z)) x)=perp (gradient (fun z=>Q (t,z)) x) :=
    (hmatch (t,x) ⟨ht,hx⟩).trans
      (AdaptedVelocityStream.perp_gradient_stream hr (hSlice t ht) (hdiv t ht) hx).symm
  have hQD (t : ℝ) (ht : t∈I) : DifferentiableOn ℝ (fun x=>Q (t,x)) (Metric.ball b r) :=
    ((hD.1 t ht).differentiableOn (by simp))
  refine ⟨hQDiff.congr ?_,hQCent.congr ?_⟩
  · intro p hp
    exact difference_eq_of_matching Metric.isOpen_ball (convex_ball b r).isPreconnected
      (hP p.1.1 hp.1) (hQD p.1.1 hp.1) (hMatch p.1.1 hp.1) hp.2.1 hp.2.2
  · intro p hp
    exact CenteredStreamMatching.centered_eq_of_perp_gradient_eq Metric.isOpen_ball
      (convex_ball b r).isPreconnected (hP p.1.1 hp.1) (hQD p.1.1 hp.1)
      (hMatch p.1.1 hp.1) hp.2.1 (by simpa only [add_sub_cancel] using hp.2.2)

end EulerLean.Patch.MatchingCenteredPotentialC1
