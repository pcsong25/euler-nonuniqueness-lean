import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine linear decay of zero normal flux toward a sphere

An ambient C1 vector field on a finite-dimensional real inner-product
space has actual scalar normal product g(x)=inner(F(x),x). Its TRUE
scalar derivative is bounded on the compact closed ball. The whole
convex-ball mean-value theorem and the actual radial projection give
|g(x)| <= C*(R-norm(x)) when g vanishes on the sphere. The zero vector
is handled directly, including dimension zero. No derivative cap,
normal-decay estimate, trace, divergence identity or IBP certificate
is assumed. This supplies a genuine uniform domination ingredient for
the classical radial-cutoff ball-divergence proof; it asserts no such
integral or Brouwer result itself.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.BallNormalFluxDecay
open Set Metric
open scoped InnerProductSpace

theorem exists_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0<R) {F : E→E} (hF : ContDiff ℝ 1 F)
    (hNormal : ∀ x:E,‖x‖=R →inner ℝ (F x) x=0) :
    ∃ C:ℝ,0<C ∧∀ x∈closedBall (0:E) R,|inner ℝ (F x) x|≤C*(R-‖x‖) := by
  let g:=fun x:E=>inner ℝ (F x) x
  have hg:ContDiff ℝ 1 g:=hF.inner ℝ contDiff_id
  have hD:Continuous (fderiv ℝ g):=hg.continuous_fderiv (by norm_num)
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hD.continuousOn
  let C:=|M|+1
  have hC:0<C:=by dsimp only [C];positivity
  have hDerivative (x:E) (hx:x∈closedBall (0:E) R):‖fderiv ℝ g x‖≤C:=
    (hM x hx).trans (by dsimp only [C];linarith only [le_abs_self M])
  refine ⟨C,hC,?_⟩
  intro x hx
  have hxR:‖x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hx
  by_cases hx0:x=0
  · subst x
    simp only [inner_zero_right,norm_zero,abs_zero,sub_zero]
    exact mul_nonneg hC.le hR.le
  have hn:0<‖x‖:=norm_pos_iff.mpr hx0
  let p:=(R/‖x‖) • x
  have hpNorm:‖p‖=R:=by
    dsimp only [p]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hn),div_mul_cancel₀ _ hn.ne']
  have hp:p∈closedBall (0:E) R:=by
    rw [mem_closedBall,dist_zero_right,hpNorm]
  have hDist:‖x-p‖=R-‖x‖:=by
    have ht:0≤R/‖x‖-1:=(sub_nonneg.mpr ((one_le_div hn).mpr hxR))
    have he:p-x=(R/‖x‖-1) • x:=by dsimp only [p];rw [sub_smul,one_smul]
    rw [norm_sub_rev,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,sub_mul,
      div_mul_cancel₀ _ hn.ne',one_mul]
  have hG0:g p=0:=hNormal p hpNorm
  have hh:‖g x-g p‖≤C*‖x-p‖:=
    (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>(hg.differentiable (by norm_num)).differentiableAt) hDerivative hp hx
  rw [hG0,sub_zero,Real.norm_eq_abs,hDist] at hh
  exact hh

end EulerLean.BallNormalFluxDecay
