/-
Actual time jets of the disk exterior forcing, source PDF85 (7.17)-(7.18).
The forcing coefficients are the ORIGINAL Fourier integrals of the real
normal field with the phase multiplying BOTH the exterior value and its
actual disk mean. Local harmonic Taylor identification precedes transfer
of the genuinely derived normalized-coefficient time derivatives.

The negative-frequency extension and physical real-part projection
preserve the actual jets. Genuine weighted derivative summability then
precedes the W1 bound C*eta^4*B. A literal finite symmetric high-band
complete-space lift has a TRUE Banach derivative with this bound uniformly
in the cutoff. No derivative of the center beyond C1, graph jet, forcing
derivative oracle or dynamic deformation estimate is supplied. An infinite
Wiener-valued derivative does not follow here merely from coefficient jets
and a pointwise-in-time summability bound, and is not asserted.
-/
import EulerLean.Patch.LocalExteriorCoefficientTime
import EulerLean.Patch.DiskExteriorForcing
import EulerLean.Patch.WienerFiniteHighBand

noncomputable section
namespace EulerLean.Patch.DiskExteriorForcingTime
open Set Filter MeasureTheory Metric Complex CircularMultiplier ExteriorTaylorCoefficients
open scoped Topology
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

def coefficients (η:ℝ) (V:ℝ→Plane→Plane) (b:ℝ→Plane) (ζ:ℝ):ℤ→ℂ:=
  fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η (V (η^2*ζ)) (b (η^2*ζ)) θ:ℂ))

theorem hasDerivAt_complex {c:ℝ→ℕ→ℂ} {d:ℕ→ℂ} {t:ℝ}
    (hc:∀n,HasDerivAt (fun s=>c s (n+1)) (d (n+1)) t) (m:ℤ):
    HasDerivAt (fun s=>DiskForcingCoefficients.complexCoefficients (c s) m)
      (DiskForcingCoefficients.complexCoefficients d m) t := by
  by_cases hm:m∈range DiskForcingCoefficients.mode
  · obtain ⟨n,rfl⟩:=hm
    simpa only [DiskForcingCoefficients.complex_at_mode] using hc n
  · simpa only [DiskForcingCoefficients.complex_outside _ _ hm] using hasDerivAt_const t (0:ℂ)

theorem hasDerivAt_real_coefficients {c:ℝ→ℕ→ℂ} {d:ℕ→ℂ} {t:ℝ}
    (hc:∀n,HasDerivAt (fun s=>c s (n+1)) (d (n+1)) t) (m:ℤ):
    HasDerivAt (fun s=>DiskForcingCoefficients.coefficients (c s) m)
      (DiskForcingCoefficients.coefficients d m) t := by
  have hp:=hasDerivAt_complex hc m
  have hn:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complex hc (-m))
  have hh:=(hp.add hn).const_mul (1/2:ℂ)
  convert! hh using 1

theorem weighted_derivative {c:ℝ→ℕ→ℂ} {t ρ:ℝ} (hρ:ρ≤1/4)
    (hc:∀n,DifferentiableAt ℝ (fun s=>c s (n+1)) t)
    (hs:Summable (fun n:ℕ=>(2:ℝ)^(n+1)*‖deriv (fun s=>c s (n+1)) t‖)):
    Summable (fun m:ℤ=>weight ρ 1 m*‖deriv (fun s=>DiskForcingCoefficients.coefficients (c s) m) t‖) ∧
    wienerNorm ρ 1 (fun m=>deriv (fun s=>DiskForcingCoefficients.coefficients (c s) m) t)≤
      DiskForcingCoefficients.boundConstant*(∑'n:ℕ,(2:ℝ)^(n+1)*‖deriv (fun s=>c s (n+1)) t‖) := by
  have he (m:ℤ):deriv (fun s=>DiskForcingCoefficients.coefficients (c s) m) t=
      DiskForcingCoefficients.coefficients (fun n=>deriv (fun s=>c s n) t) m:=
    (hasDerivAt_real_coefficients (d:=fun n=>deriv (fun s=>c s n) t) (fun n=>(hc n).hasDerivAt) m).deriv
  simp_rw [he]
  exact DiskForcingCoefficients.weighted_bound hρ hs

theorem coefficients_eq {I:Set ℝ} {b:ℝ→Plane} {S:Set (ℝ×Plane)} (hS:IsOpen S)
    {V:ℝ→Plane→Plane} (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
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
  have hVs:ContDiffOn ℝ (⊤:ℕ∞) (V s) U:=hV.comp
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
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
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
    (LocalExteriorCoefficientTime.hasDerivAt_normalized_coefficient
      hI hb hS hV hdiv hcurl hR hTube η ζ hζ n).differentiableAt
  have hs:=LocalExteriorCoefficientTime.normalized_derivative_sum
    hI hb hS hV hdiv hcurl hR hη hηR hTube hζ hB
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

def finiteState (ρ:ℝ) (N:ℕ) (f:ℤ→ℂ):WeightedWienerSpace.Space ℤ:=
  ∑m∈WienerFiniteHighBand.band N,lp.single 1 m ((weight ρ 1 m:ℂ)*f m)

theorem finiteState_eq (ρ:ℝ) (N:ℕ) (f:ℤ→ℂ):finiteState ρ N f=
    WeightedWienerSpace.ofCoefficients (weight_pos ρ 1) (WienerFiniteHighBand.truncate N f)
      (WienerFiniteHighBand.truncate_summable ρ 1 N f) := by
  apply lp.ext
  funext m
  simp only [finiteState,lp.coeFn_sum,lp.single_apply,Finset.sum_apply,Finset.sum_pi_single,
    WeightedWienerSpace.ofCoefficients]
  by_cases hm:m∈WienerFiniteHighBand.band N <;>
    simp only [WienerFiniteHighBand.truncate,indicator_apply,Finset.mem_coe,hm,if_true,if_false,mul_zero]

theorem coefficients_finiteState (ρ:ℝ) (N:ℕ) (f:ℤ→ℂ):
    WeightedWienerSpace.coefficients (weight ρ 1) (finiteState ρ N f)=WienerFiniteHighBand.truncate N f := by
  rw [finiteState_eq,WeightedWienerSpace.coefficients_ofCoefficients]

theorem norm_finiteState_le (ρ:ℝ) (N:ℕ) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)):
    ‖finiteState ρ N f‖≤wienerNorm ρ 1 f := by
  rw [WeightedWienerSpace.norm_eq_wienerNorm,coefficients_finiteState]
  exact WienerFiniteHighBand.truncate_weighted ρ 1 N hf

theorem hasDerivAt_finiteState (ρ:ℝ) (N:ℕ) {f:ℝ→ℤ→ℂ} {d:ℤ→ℂ} {t:ℝ}
    (hd:∀m,HasDerivAt (fun s=>f s m) (d m) t):
    HasDerivAt (fun s=>finiteState ρ N (f s)) (finiteState ρ N d) t := by
  have hj (m:ℤ):HasDerivAt (fun s=>lp.single 1 m ((weight ρ 1 m:ℂ)*f s m))
      (lp.single 1 m ((weight ρ 1 m:ℂ)*d m):WeightedWienerSpace.Space ℤ) t:=by
    have hh:=((lp.singleContinuousLinearMap ℂ (fun _:ℤ=>ℂ) 1 m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hd m).const_mul (weight ρ 1 m:ℂ))
    simpa only [ContinuousLinearMap.coe_restrictScalars,lp.singleContinuousLinearMap_apply] using! hh
  exact HasDerivAt.fun_sum (fun m (_:m∈WienerFiniteHighBand.band N)=>hj m)

theorem source_finite_derivative {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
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
  have hh:=source_derivative_bound hI hb hS hV hdiv hcurl hR hη hηR hρ hTube hζ hA hB
  exact ⟨hasDerivAt_finiteState ρ N (fun m=>(hh.1 m).hasDerivAt),
    (norm_finiteState_le ρ N hh.2.1).trans hh.2.2⟩

end EulerLean.Patch.DiskExteriorForcingTime
