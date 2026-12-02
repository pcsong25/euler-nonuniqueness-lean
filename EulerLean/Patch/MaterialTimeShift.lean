/-
Exact original physical time translations for actual material forcing
and Jacobians, source PDF86--87 restart bookkeeping. These identities
hold for the literal raw first moment and true derivatives; no smooth
moving frame, assigned jet or moment differentiability is assumed.
-/
import EulerLean.Patch.MaterialDiskForcingTime
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace EulerLean.Patch.MaterialTimeShift
open Euler

theorem firstMoment (μ:ℝ→Plane→ℝ) (t₀ t:ℝ):
    MaterialDiskForcingTime.firstMoment (fun τ=>μ (t₀+τ)) t=
      MaterialDiskForcingTime.firstMoment μ (t₀+t):=rfl

theorem deriv_firstMoment (μ:ℝ→Plane→ℝ) (t₀ t:ℝ):
    deriv (MaterialDiskForcingTime.firstMoment (fun τ=>μ (t₀+τ))) t=
      deriv (MaterialDiskForcingTime.firstMoment μ) (t₀+t):=by
  exact deriv_comp_const_add (MaterialDiskForcingTime.firstMoment μ) t₀ t

theorem materialJacobian (V:ℝ→Plane→Plane) (t₀ t:ℝ) (x v:Plane):
    MaterialStreamHessian.materialJacobian (Function.uncurry (fun τ=>V (t₀+τ))) v (t,x)=
      MaterialStreamHessian.materialJacobian (Function.uncurry V) v (t₀+t,x):=by
  have he:MaterialStreamHessian.spatialJacobian (Function.uncurry (fun τ=>V (t₀+τ)))=
      fun p:ℝ×Plane=>MaterialStreamHessian.spatialJacobian (Function.uncurry V) ((t₀,(0:Plane))+p):=by
    funext p
    simp only [MaterialStreamHessian.spatialJacobian,Function.uncurry_apply_pair,
      Prod.fst_add,Prod.snd_add,zero_add]
  unfold MaterialStreamHessian.materialJacobian
  rw [he,fderiv_comp_add_left]
  simp only [Prod.mk_add_mk,zero_add]

end EulerLean.Patch.MaterialTimeShift
