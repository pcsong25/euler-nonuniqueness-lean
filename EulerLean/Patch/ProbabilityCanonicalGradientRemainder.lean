import EulerLean.Patch.TwoCenterProbabilityKernelJetDifference

/-!
# Actual probability-source gradient remainder and its separated difference

Source PDF42 and47--48. The actual canonical velocity of an arbitrary
bounded compact probability is compared to the point kernel at its TRUE
raw centroid. Actual first/variance and reciprocal rows are integrable
before the existing reciprocal Taylor estimate passes through the genuine
bounded REAL linear coefficient-to-gradient map. Actual off-source K/DK
rows and HasFDerivAt identify the ORIGINAL canonical Jacobian before its
88*variance/ell^4 error is used.

The difference theorem uses ONE whole convex receiver region with genuine
centroid clearance at EVERY point. Its derivative is the derivative of the
actual velocity remainder, so primary ambient mean value gives a D^-4
source averaging error difference. No Dirac density, radial symmetry,
supplied canonical derivative/error/Lipschitz law, PDE, current transport,
phase or outgoing growth certificate is assumed. The static result will
be applied to original transported probabilities with those properties
derived separately. Full outgoing5.6 and pair geometry remain open.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ProbabilityCanonicalGradientRemainder
open Set Filter MeasureTheory Euler CorrectedEnergyStatic KernelGradient KernelSecondOperator
open RadialKernelJetDifference
open scoped ENNReal Topology

private def gradientMap : Plane→L[ℝ](Plane→L[ℝ]Plane) :=
  antiLinearMap.comp (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I))

private theorem gradientMap_inversePower (z:Plane) : gradientMap (inversePower 1 z)=gradient z := by
  simp only [gradientMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,antiLinearMap_apply,inversePower,KernelGradient.gradient,Nat.reduceAdd,mul_one_div]

private theorem norm_gradientMap (c:Plane) : ‖gradientMap c‖=‖c‖ := by
  simp only [gradientMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,antiLinearMap_apply,norm_antiLinear,norm_mul,norm_neg,Complex.norm_I,one_mul]

theorem at_point {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hcarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    (x:Plane) (hx:ell≤‖x-center μ‖) :
    Integrable μ volume ∧ Integrable (fun y:Plane=>μ y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x-y)) x ∧
    HasFDerivAt (fun z:Plane=>canonicalVelocity μ z-kernel (z-center μ))
      (fderiv ℝ (canonicalVelocity μ) x-gradient (x-center μ)) x ∧
    ‖fderiv ℝ (canonicalVelocity μ) x-gradient (x-center μ)‖≤(88/ell^4)*variance μ := by
  have h:=ProbabilityInversePowerAverage.bound hTop hpos hmass hr hell hfar hcarrier x hx 1 (by decide)
  have hDK:Integrable (fun y:Plane=>μ y • gradient (x-y)) volume := by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integrable_comp h.2.2.2.2.1
  have hEq:(∫y:Plane,μ y • gradient (x-y))=gradientMap (∫y:Plane,μ y • inversePower 1 (x-y)) := by
    simpa only [map_smul,gradientMap_inversePower] using gradientMap.integral_comp_comm h.2.2.2.2.1
  have hFD:=OffSourceKernelIntegral.hasFDerivAt h.1 aemeasurable_id (half_pos hell) h.2.2.2.1
  have hF:HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x-y)) x := by
    simpa only [id_eq] using! hFD.2.2
  have hx0:x-center μ≠0:=norm_pos_iff.mp (hell.trans_le hx)
  have hK:HasFDerivAt (fun z:Plane=>kernel (z-center μ)) (gradient (x-center μ)) x := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using!
      (hasFDerivAt_kernel hx0).comp x ((hasFDerivAt_id x).sub_const (center μ))
  refine ⟨h.1,h.2.1,h.2.2.1,hFD.1,hDK,hF,?_,?_⟩
  · exact hF.differentiableAt.hasFDerivAt.sub hK
  · rw [hF.fderiv,hEq,←gradientMap_inversePower,←map_sub,norm_gradientMap]
    exact h.2.2.2.2.2

theorem difference {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hcarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    {S:Set Plane} (hS:Convex ℝ S) (hgap:∀z∈S,ell≤‖z-center μ‖)
    {x y:Plane} (hx:x∈S) (hy:y∈S) :
    ‖(canonicalVelocity μ x-kernel (x-center μ))-
      (canonicalVelocity μ y-kernel (y-center μ))‖≤(88/ell^4)*variance μ*‖x-y‖ := by
  have hEach (z:Plane) (hz:z∈S):=at_point hTop hpos hmass hr hell hfar hcarrier z (hgap z hz)
  apply hS.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hEach z hz).2.2.2.2.2.2.1.differentiableAt)
    (fun z hz=>?_) hy hx
  rw [(hEach z hz).2.2.2.2.2.2.1.fderiv]
  exact (hEach z hz).2.2.2.2.2.2.2

end EulerLean.Patch.ProbabilityCanonicalGradientRemainder
