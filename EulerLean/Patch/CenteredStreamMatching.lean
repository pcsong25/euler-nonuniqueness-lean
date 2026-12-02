import EulerLean.Patch.AdaptedParameterScalarC1
import EulerLean.Patch.AdaptedVelocityStream
import EulerLean.Euler.StreamTestDerivatives

/-!
# The original centered scalar is independent of a matching stream gauge

Source PDF pp.78--79, equation (7.5): only the regular stream after removing
its constant and linear terms enters the adapted scalar. Equal actual
stream velocities imply equal actual spatial derivatives; the primary
connected-open mean-value theorem then identifies the true centered
remainders. Finite point streams and their actual center derivatives are
retained, with the source circulation, rotation and 24th power unchanged.

For ONE prescribed scalar with only spatial differentiability, matching
an actual joint C1, spatially smooth divergence-free field on the SAME
open cylinder derives joint C1 of the literal full parameter scalar. The
radial primitive is used inside the proof and its value is transferred
by the proved centered identity. No time derivative of the prescribed
scalar, gauge regularity, assigned derivative or endpoint time jet is
assumed or concluded. Closed-time moment transport remains separate.
-/

noncomputable section
namespace EulerLean.Patch.CenteredStreamMatching
open Set Filter Euler AdaptedRadius AdaptedParameterScalar
open scoped Topology

theorem fderiv_eq_of_perp_gradient_eq {P Q : Plane → ℝ} {x : Plane}
    (h : perp (gradient P x)=perp (gradient Q x)) :
    fderiv ℝ P x=fderiv ℝ Q x := by
  have hg : gradient P x=gradient Q x := by
    have hh := congrArg perp h
    simpa only [perp_perp,neg_inj] using hh
  rw [←toDual_gradient,←toDual_gradient,hg]

theorem centered_eq_of_fderiv_eq {P Q : Plane → ℝ} {S : Set Plane}
    (hS : IsOpen S) (hc : IsPreconnected S)
    (hP : DifferentiableOn ℝ P S) (hQ : DifferentiableOn ℝ Q S)
    (hD : ∀x∈S,fderiv ℝ P x=fderiv ℝ Q x)
    {b h : Plane} (hb : b∈S) (hh : b+h∈S) :
    centeredStream P b h=centeredStream Q b h := by
  have he : EqOn (fun x=>P x-P b) (fun x=>Q x-Q b) S :=
    hS.eqOn_of_fderiv_eq hc (hP.sub_const _) (hQ.sub_const _)
      (fun x hx=>by simpa only [fderiv_sub_const] using hD x hx) hb (by simp)
  unfold centeredStream
  have hv : P (b+h)-P b=Q (b+h)-Q b := he hh
  rw [hv,hD b hb]

theorem centered_eq_of_perp_gradient_eq {P Q : Plane → ℝ} {S : Set Plane}
    (hS : IsOpen S) (hc : IsPreconnected S)
    (hP : DifferentiableOn ℝ P S) (hQ : DifferentiableOn ℝ Q S)
    (hV : ∀x∈S,perp (gradient P x)=perp (gradient Q x))
    {b h : Plane} (hb : b∈S) (hh : b+h∈S) :
    centeredStream P b h=centeredStream Q b h :=
  centered_eq_of_fderiv_eq hS hc hP hQ
    (fun x hx=>fderiv_eq_of_perp_gradient_eq (hV x hx)) hb hh

theorem scalar_eq_of_matching_streams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {P Q : ℝ×Plane → ℝ} {a : Parameters ι} {x : Plane}
    {S : Set Plane} (hS : IsOpen S) (hc : IsPreconnected S)
    (hP : DifferentiableOn ℝ (fun y=>P (a.1,y)) S)
    (hQ : DifferentiableOn ℝ (fun y=>Q (a.1,y)) S)
    (hV : ∀y∈S,perp (gradient (fun z=>P (a.1,z)) y)=
      perp (gradient (fun z=>Q (a.1,z)) y))
    (hb : a.2.1 i∈S) (hx : x∈S)
    (hsep : ∀j∈Finset.univ.erase i,a.2.1 i≠a.2.1 j) :
    scalar ε i P (a,x)=scalar ε i Q (a,x) := by
  have hDb := fderiv_eq_of_perp_gradient_eq (hV (a.2.1 i) hb)
  have hrem := centered_eq_of_fderiv_eq hS hc hP hQ
    (fun y hy=>fderiv_eq_of_perp_gradient_eq (hV y hy)) hb
    (show a.2.1 i+(x-a.2.1 i)∈S by simpa only [add_sub_cancel] using hx)
  have hPb := hP.differentiableAt (hS.mem_nhds hb)
  have hQb := hQ.differentiableAt (hS.mem_nhds hb)
  rw [scalar_eq_physical,scalar_eq_physical,
    AdaptedParameterScalarC1.fderiv_regularStream ε i hsep hPb,
    AdaptedParameterScalarC1.fderiv_regularStream ε i hsep hQb,hDb]
  have hv : P (a.1,x)-P (a.1,a.2.1 i)=Q (a.1,x)-Q (a.1,a.2.1 i) := by
    simpa only [centeredStream,add_sub_cancel,hDb,sub_left_inj] using hrem
  unfold regularStream regularPointStream
  congr 4
  linarith [hv]

theorem contDiffOn_actual_matching_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0<r) {V : ℝ×Plane → Plane}
    (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hSlice : ∀t∈I,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball b r))
    (hdiv : ∀t∈I,∀x∈Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    {P : ℝ×Plane → ℝ}
    (hP : ∀t∈I,DifferentiableOn ℝ (fun x=>P (t,x)) (Metric.ball b r))
    (hmatch : ∀p∈I ×ˢ Metric.ball b r,StreamTestDerivatives.streamTest P p=V p) :
    ContDiffOn ℝ 1 (scalar ε i P) (domain i (I ×ˢ Metric.ball b r)) := by
  have hQ := AdaptedParameterScalarC1.contDiffOn_radial_scalar ε i hI hr hV hSlice hdiv
  apply hQ.congr
  intro p hp
  have ht : p.1.1∈I := hp.1.1
  apply scalar_eq_of_matching_streams ε i Metric.isOpen_ball (convex_ball b r).isPreconnected
    (hP p.1.1 ht)
    ((LocalStreamFunction.contDiffOn_stream hr (hSlice p.1.1 ht) (hdiv p.1.1 ht)).differentiableOn
      (by simp))
    (fun y hy=>?_) hp.2.1.2 hp.1.2 (fun j hj=>(hp.2.2 j hj).2)
  exact (hmatch (p.1.1,y) ⟨ht,hy⟩).trans
    (AdaptedVelocityStream.perp_gradient_stream hr (hSlice p.1.1 ht) (hdiv p.1.1 ht) hy).symm

end EulerLean.Patch.CenteredStreamMatching
