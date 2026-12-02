/-
All real spatial derivative orders from genuine exterior div/curl,
source3.18. Actual conjugate Cauchy--Riemann implies holomorphy. Primary
Cauchy estimates for the actual function, scalar restriction of its
iterated Frechet derivatives and conjugation isometry give the REAL
operator norms. No analytic or all-order derivative bound is input.
This local calculus leaf is separate from off-source kernel cancellation.
-/
import EulerLean.Patch.ExteriorComplexAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
namespace EulerLean.Patch.ExteriorRealCauchyBounds
open Set Metric Euler Euler.PlanarDivCurl Euler.PlanarConvection

theorem norm_iteratedFDeriv_le {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane}
    (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R M:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hM:∀x∈sphere b R,‖V x‖≤M) (n:ℕ):
    ContDiffAt ℝ (⊤:ℕ∞) V b ∧ ‖iteratedFDeriv ℝ n V b‖≤n.factorial*M/R^n:=by
  let F:Plane→Plane:=fun z=>star (V z)
  have ha:=ExteriorComplexAnalytic.analyticOnNhd_conjugate hS hV hdiv hcurl
  have hb:b∈S:=hball (Metric.mem_closedBall_self hR.le)
  have hFc:ContDiffAt ℂ (⊤:ℕ∞) F b:=(ha b hb).contDiffAt
  have hFR:ContDiffAt ℝ (⊤:ℕ∞) F b:=hFc.restrict_scalars ℝ
  have hVC:ContDiffAt ℝ (⊤:ℕ∞) V b:=by
    have hh:=Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp b hFR
    change ContDiffAt ℝ (⊤:ℕ∞) (fun z=>star (star (V z))) b at hh
    simpa only [star_star] using hh
  have hFn:ContDiffAt ℂ (n:ℕ∞) F b:=hFc.of_le (by exact_mod_cast (show (n:ℕ∞)≤⊤ from le_top))
  have hNorm:‖iteratedFDeriv ℝ n V b‖=‖iteratedDeriv n F b‖:=by
    calc
      _ = ‖iteratedFDeriv ℝ n F b‖:=by
        simpa only [F,Function.comp_def,Complex.conjLIE_apply,Complex.star_def] using
          (Complex.conjLIE.norm_iteratedFDeriv_comp_left V b n).symm
      _ = ‖iteratedFDeriv ℂ n F b‖:=by
        rw [←hFn.restrictScalars_iteratedFDeriv (𝕜:=ℝ),Function.comp_apply,
          ContinuousMultilinearMap.norm_restrictScalars]
      _ = _:=norm_iteratedFDeriv_eq_norm_iteratedDeriv
  have hDiff:DiffContOnCl ℂ F (ball b R):=
    ((ExteriorComplexAnalytic.differentiableOn_conjugate hS hV hdiv hcurl).mono
      (closure_ball_subset_closedBall.trans hball)).diffContOnCl
  refine ⟨hVC,?_⟩
  rw [hNorm]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hDiff
    (fun x hx=>by simpa only [F,norm_star] using hM x hx)

end EulerLean.Patch.ExteriorRealCauchyBounds
