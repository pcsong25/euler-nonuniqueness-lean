import EulerLean.Patch.LocalExteriorCoefficientTimeC1
import EulerLean.Patch.DiskExteriorForcingTime

/-!
# Actual disk forcing time jets from first time regularity

Source PDF p.85 (7.17), pp.86--87. Actual joint C1 of the original field
and its ACTUAL spatial Jacobian suffices. Static div/curl and true Taylor
coefficients identify the LITERAL original disk force before differentiating
on a genuine neighborhood of the actual eta-squared clock. Positive
weighted derivative summability precedes the sharp4*Cd*eta^4*B estimate.
The finite Fourier state has its actual Banach derivative and the SAME
bound. No temporal infinity, second center derivative, assigned forcing
jet, derivative norm, contour dynamics or continuation oracle is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.DiskExteriorForcingTimeC1
open Set Filter MeasureTheory Metric Complex CircularMultiplier ExteriorTaylorCoefficients DiskExteriorForcingTime
open scoped Topology

theorem coefficients_eq {I:Set ℝ} {b:ℝ→Plane} {S:Set (ℝ×Plane)} (hS:IsOpen S)
    {V:ℝ→Plane→Plane} (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A η ζ:ℝ} (hR:0<R) (hη:0<η) (hηR:η≤R/4)
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S) (hζ:η^2*ζ∈I)
    (hA:∀z∈sphere (0:Plane) R,‖fderiv ℝ (V (η^2*ζ)) (b (η^2*ζ)+z)‖≤A):
    coefficients η V b ζ=DiskForcingCoefficients.coefficients
      (normalizedCoefficient η (V (η^2*ζ)) (b (η^2*ζ))) := by
  let s:=η^2*ζ
  let U:Set Plane:=(fun x:Plane=>(s,x))⁻¹' S
  have hU:IsOpen U:=hS.preimage (continuous_const.prodMk continuous_id)
  have hVs:ContDiffOn ℝ 1 (V s) U:=hV.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx=>hx)
  have hball:closedBall (b s) R⊆U:=by
    intro x hx
    have hz:x-b s∈closedBall (0:Plane) R:=by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
    change (s,x)∈S
    simpa only [add_sub_cancel] using hTube s hζ (x-b s) hz
  have hA':∀x∈sphere (b s) R,‖fderiv ℝ (V s) x‖≤A:=by
    intro x hx
    have hz:x-b s∈sphere (0:Plane) R:=by
      simpa only [mem_sphere,dist_eq_norm,sub_zero] using hx
    simpa only [s,add_sub_cancel] using hA (x-b s) hz
  exact funext (DiskExteriorForcing.actual_coefficients hU (hVs.differentiableOn (by simp))
    (fun x hx=>hdiv (s,x) hx) (fun x hx=>hcurl (s,x) hx) hR hball hA' hη hηR).2.2

theorem source_derivative_bound {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A η ζ B ρ:ℝ} (hR:0<R) (hη:0<η) (hηR:η≤R/4) (hρ:ρ≤1/4)
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S) (hζ:η^2*ζ∈I)
    (hA:∀s∈I,∀z∈sphere (0:Plane) R,‖fderiv ℝ (V s) (b s+z)‖≤A)
    (hB:∀z∈sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian V.uncurry (deriv b (η^2*ζ))
        (η^2*ζ,b (η^2*ζ)+z)‖≤B):
    (∀m:ℤ,DifferentiableAt ℝ (fun s=>coefficients η V b s m) ζ) ∧
    Summable (fun m:ℤ=>weight ρ 1 m*‖deriv (fun s=>coefficients η V b s m) ζ‖) ∧
    wienerNorm ρ 1 (fun m=>deriv (fun s=>coefficients η V b s m) ζ)≤
      (4*DiskForcingCoefficients.boundConstant)*η^4*B := by
  let c:ℝ→ℕ→ℂ:=fun s=>normalizedCoefficient η (V (η^2*s)) (b (η^2*s))
  have hc (n:ℕ):DifferentiableAt ℝ (fun s=>c s (n+1)) ζ:=
    (LocalExteriorCoefficientTimeC1.hasDerivAt_normalized_coefficient
      hI hb hS hV hG hdiv hcurl hR hTube η ζ hζ n).differentiableAt
  have hs:=LocalExteriorCoefficientTimeC1.normalized_derivative_sum
    hI hb hS hV hG hdiv hcurl hR hη hηR hTube hζ hB
  have he:coefficients η V b =ᶠ[𝓝 ζ] fun s=>DiskForcingCoefficients.coefficients (c s):=by
    have ht:Continuous (fun s:ℝ=>η^2*s):=continuous_const.mul continuous_id
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hI.mem_nhds hζ)] with s hs
    exact coefficients_eq hS hV hdiv hcurl hR hη hηR hTube hs (hA _ hs)
  have hd (m:ℤ):HasDerivAt (fun s=>coefficients η V b s m)
      (DiskForcingCoefficients.coefficients (fun n=>deriv (fun s=>c s n) ζ) m) ζ:=by
    apply (hasDerivAt_real_coefficients (d:=fun n=>deriv (fun s=>c s n) ζ) (fun n=>(hc n).hasDerivAt) m).congr_of_eventuallyEq
    exact he.mono (fun _ h=>congrFun h m)
  have hderiv:(fun m:ℤ=>deriv (fun s=>coefficients η V b s m) ζ)=
      (fun m:ℤ=>deriv (fun s=>DiskForcingCoefficients.coefficients (c s) m) ζ):=by
    funext m
    rw [(hd m).deriv,(hasDerivAt_real_coefficients (d:=fun n=>deriv (fun s=>c s n) ζ) (fun n=>(hc n).hasDerivAt) m).deriv]
  have hw:=weighted_derivative hρ hc hs.1
  refine ⟨fun m=>(hd m).differentiableAt,?_,?_⟩
  · change Summable (fun m=>weight ρ 1 m*‖(fun j=>deriv (fun s=>coefficients η V b s j) ζ) m‖)
    rw [hderiv]
    exact hw.1
  · rw [hderiv]
    exact hw.2.trans ((mul_le_mul_of_nonneg_left hs.2 DiskForcingCoefficients.boundConstant_pos.le).trans_eq (by ring))

theorem source_finite_derivative {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A η ζ B ρ:ℝ} (hR:0<R) (hη:0<η) (hηR:η≤R/4) (hρ:ρ≤1/4)
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S) (hζ:η^2*ζ∈I)
    (hA:∀s∈I,∀z∈sphere (0:Plane) R,‖fderiv ℝ (V s) (b s+z)‖≤A)
    (hB:∀z∈sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian V.uncurry (deriv b (η^2*ζ))
        (η^2*ζ,b (η^2*ζ)+z)‖≤B) (N:ℕ):
    HasDerivAt (fun s=>finiteState ρ N (coefficients η V b s))
      (finiteState ρ N (fun m=>deriv (fun s=>coefficients η V b s m) ζ)) ζ ∧
    ‖finiteState ρ N (fun m=>deriv (fun s=>coefficients η V b s m) ζ)‖≤
      (4*DiskForcingCoefficients.boundConstant)*η^4*B := by
  have hh:=source_derivative_bound hI hb hS hV hG hdiv hcurl hR hη hηR hρ hTube hζ hA hB
  exact ⟨hasDerivAt_finiteState ρ N (fun m=>(hh.1 m).hasDerivAt),
    (norm_finiteState_le ρ N hh.2.1).trans hh.2.2⟩

end EulerLean.Patch.DiskExteriorForcingTimeC1
