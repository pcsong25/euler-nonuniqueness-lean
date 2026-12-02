import EulerLean.Patch.LocalExteriorCoefficientTime

/-!
# Actual exterior Fourier time jets with first time regularity

Source PDF p.85 (7.17) and pp.86--87. Actual joint C1 of the ORIGINAL
velocity and its ACTUAL spatial Jacobian suffices for the moving circle
coefficient calculus. Genuine compact-circle derivative domination
precedes the actual time jet. No joint time C2/infinity, second center
derivative, prescribed Fourier jet or weighted derivative sum is input.

The original real div/curl identities identify the actual complex Taylor
coefficients before time differentiation. The eta-squared clock then
gives EXACT eta^(n+4) jets and positive derivative summability BEFORE
its sharp 4*eta^4*B bound. All material derivatives are evaluated along
the SAME supplied C1 center and actual spatial circle; no new field,
moving-frame smoothness or contour/centroid ODE is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.LocalExteriorCoefficientTimeC1
open Set Filter MeasureTheory Metric Complex ExteriorCoefficientTime LocalExteriorCoefficientTime
open scoped Topology Interval

theorem gradient_data {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane} (hb:ContDiffOn ℝ 1 b I)
    {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S) {R:ℝ}
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S):
    ContinuousOn (centeredGradient V b).uncurry (I ×ˢ closedBall (0:Plane) R) ∧
    ContinuousOn (centeredMaterialGradient V b).uncurry (I ×ˢ closedBall (0:Plane) R) ∧
    ∀s∈I,∀z∈closedBall (0:Plane) R,
      HasDerivAt (fun τ=>centeredGradient V b τ z) (centeredMaterialGradient V b s z) s := by
  let p:ℝ×Plane→ℝ×Plane:=fun q=>(q.1,b q.1+q.2)
  have hp:ContinuousOn p (I ×ˢ closedBall (0:Plane) R):=
    continuousOn_fst.prodMk ((hb.continuousOn.comp continuousOn_fst (fun _ h=>h.1)).add continuousOn_snd)
  have hpS:MapsTo p (I ×ˢ closedBall (0:Plane) R) S:=fun q h=>hTube q.1 h.1 q.2 h.2
  have hJ:=hG
  have hJc:ContinuousOn (fun q=>MaterialStreamHessian.spatialJacobian V.uncurry (p q))
      (I ×ˢ closedBall (0:Plane) R):=hJ.continuousOn.comp hp hpS
  have hDJc:ContinuousOn (fun q=>fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (p q))
      (I ×ˢ closedBall (0:Plane) R):=
    (hJ.continuousOn_fderiv_of_isOpen hS (by norm_num)).comp hp hpS
  have hv:ContinuousOn (fun q:ℝ×Plane=>((1:ℝ),deriv b q.1)) (I ×ˢ closedBall (0:Plane) R):=
    continuousOn_const.prodMk ((hb.continuousOn_deriv_of_isOpen hI (by norm_num)).comp continuousOn_fst
      (fun _ h=>h.1))
  have hGc:ContinuousOn (fun q=>star (MaterialStreamHessian.spatialJacobian V.uncurry (p q) (1:Plane)))
      (I ×ˢ closedBall (0:Plane) R):=
    (hJc.clm_apply (continuousOn_const:ContinuousOn (fun _:ℝ×Plane=>(1:Plane))
      (I ×ˢ closedBall (0:Plane) R))).star
  have hMc:ContinuousOn (fun q=>fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry)
      (p q) ((1:ℝ),deriv b q.1)) (I ×ˢ closedBall (0:Plane) R):=hDJc.clm_apply hv
  have hDc:ContinuousOn (fun q=>star ((fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry)
      (p q) ((1:ℝ),deriv b q.1)) (1:Plane))) (I ×ˢ closedBall (0:Plane) R):=
    (hMc.clm_apply (continuousOn_const:ContinuousOn (fun _:ℝ×Plane=>(1:Plane))
      (I ×ˢ closedBall (0:Plane) R))).star
  refine ⟨hGc,hDc,?_⟩
  intro s hs z hz
  have hbs:=((hb.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hps:HasDerivAt (fun τ:ℝ=>(τ,b τ+z)) ((1:ℝ),deriv b s) s:=
    (hasDerivAt_id s).prodMk (hbs.add_const z)
  have hj:HasFDerivAt (MaterialStreamHessian.spatialJacobian V.uncurry)
      (fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (s,b s+z)) (s,b s+z):=
    ((hJ.contDiffAt (hS.mem_nhds (hTube s hs z hz))).differentiableAt (by norm_num)).hasFDerivAt
  have hAlong:HasDerivAt (fun τ=>MaterialStreamHessian.spatialJacobian V.uncurry (τ,b τ+z))
      (fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (s,b s+z) (1,deriv b s)) s:=
    by simpa only [Function.comp_def] using! hj.comp_hasDerivAt s hps
  have hd:HasDerivAt (fun τ=>MaterialStreamHessian.spatialJacobian V.uncurry (τ,b τ+z) (1:Plane))
      (fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (s,b s+z) (1,deriv b s) (1:Plane)) s:=
    by simpa only [map_zero,add_zero] using! hAlong.clm_apply (hasDerivAt_const s (1:Plane))
  convert! Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd using 1

theorem hasDerivAt_taylor_coefficient {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap
      (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap
      (fderiv ℝ (V p.1) p.2)=0)
    {R:ℝ} (hR:0<R) (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S)
    {t:ℝ} (ht:t∈I) (n:ℕ):
    HasDerivAt (fun s=>ExteriorTaylorCoefficients.coefficient (V s) (b s) (n+1))
      (ExteriorCoefficientTime.coefficient R n (centeredMaterialGradient V b t)) t := by
  have hdata:=gradient_data hI hb hS hG hTube
  have hd:=hasDerivAt_coefficient hI hR hdata.1 hdata.2.1 hdata.2.2 ht n
  have he (s:ℝ) (hs:s∈I):ExteriorCoefficientTime.coefficient R n (centeredGradient V b s)=
      ExteriorTaylorCoefficients.coefficient (V s) (b s) (n+1):=by
    let U:Set Plane:=(fun x:Plane=>(s,x))⁻¹' S
    have hU:IsOpen U:=hS.preimage (continuous_const.prodMk continuous_id)
    have hVs:ContDiffOn ℝ 1 (V s) U:=hV.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx=>hx)
    have hball:closedBall (b s) R⊆U:=by
      intro x hx
      have hz:x-b s∈closedBall (0:Plane) R:=by
        simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
      change (s,x)∈S
      simpa only [add_sub_cancel] using hTube s hs (x-b s) hz
    exact coefficient_eq_centered_taylor hU (hVs.differentiableOn (by simp))
      (fun x hx=>hdiv (s,x) hx) (fun x hx=>hcurl (s,x) hx) hR hball n
  apply hd.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds ht] with s hs
  exact (he s hs).symm

theorem hasDerivAt_normalized_coefficient {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R:ℝ} (hR:0<R) (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S)
    (η ζ:ℝ) (hζ:η^2*ζ∈I) (n:ℕ):
    HasDerivAt (fun s=>ExteriorTaylorCoefficients.normalizedCoefficient η
      (V (η^2*s)) (b (η^2*s)) (n+1))
      ((η:ℂ)^(n+4)*ExteriorCoefficientTime.coefficient R n
        (centeredMaterialGradient V b (η^2*ζ))) ζ := by
  have hd:=hasDerivAt_taylor_coefficient hI hb hS hV hG hdiv hcurl hR hTube hζ n
  have ht:HasDerivAt (fun s:ℝ=>η^2*s) (η^2) ζ:=by
    simpa only [mul_one,id_eq] using! (hasDerivAt_id ζ).const_mul (η^2)
  have hh:=(hd.scomp ζ ht).const_mul ((η:ℂ)^(n+2))
  convert! hh using 1
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring

theorem normalized_derivative_sum {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ 1 V.uncurry S)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian V.uncurry) S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R η ζ B:ℝ} (hR:0<R) (hη:0<η) (hηR:η≤R/4)
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S) (hζ:η^2*ζ∈I)
    (hB:∀z∈sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian V.uncurry (deriv b (η^2*ζ))
        (η^2*ζ,b (η^2*ζ)+z)‖≤B):
    Summable (fun n:ℕ=>(2:ℝ)^(n+1)*‖deriv (fun s=>ExteriorTaylorCoefficients.normalizedCoefficient η
      (V (η^2*s)) (b (η^2*s)) (n+1)) ζ‖) ∧
    (∑'n:ℕ,(2:ℝ)^(n+1)*‖deriv (fun s=>ExteriorTaylorCoefficients.normalizedCoefficient η
      (V (η^2*s)) (b (η^2*s)) (n+1)) ζ‖)≤4*η^4*B := by
  have hD:∀z∈sphere (0:Plane) R,‖centeredMaterialGradient V b (η^2*ζ) z‖≤B:=by
    intro z hz
    rw [centeredMaterialGradient,norm_star]
    exact ((MaterialStreamHessian.materialJacobian V.uncurry (deriv b (η^2*ζ))
      (η^2*ζ,b (η^2*ζ)+z)).le_opNorm (1:Plane)).trans (by simpa only [norm_one,mul_one] using hB z hz)
  have hB0:0≤B:=by
    have h:=ExteriorCoefficientTime.coefficient_bound hR hD 0
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,div_one] at h
    exact (norm_nonneg _).trans h
  have hC (n:ℕ):‖ExteriorCoefficientTime.coefficient R n (centeredMaterialGradient V b (η^2*ζ))‖≤B/R^n:=by
    apply (le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      (ExteriorCoefficientTime.coefficient_bound hR hD n)
    have hn:0≤(n:ℝ):=Nat.cast_nonneg n
    linarith
  have hr0:0≤2*η/R:=by positivity
  have hr:2*η/R≤1/2:=(div_le_iff₀ hR).mpr (by linarith)
  have hPt (n:ℕ):(2:ℝ)^(n+1)*‖deriv (fun s=>ExteriorTaylorCoefficients.normalizedCoefficient η
      (V (η^2*s)) (b (η^2*s)) (n+1)) ζ‖≤(2*η^4*B)*(1/2:ℝ)^n:=by
    rw [(hasDerivAt_normalized_coefficient hI hb hS hV hG hdiv hcurl hR hTube η ζ hζ n).deriv,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη.le]
    calc
      _ ≤ (2:ℝ)^(n+1)*(η^(n+4)*(B/R^n)):=by gcongr; exact hC n
      _ = (2*η^4*B)*(2*η/R)^n:=by
        simp only [mul_pow,div_pow,pow_succ]
        ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) (by positivity)
  have hgeo:Summable (fun n:ℕ=>(1/2:ℝ)^n):=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs:=(hgeo.mul_left (2*η^4*B)).of_nonneg_of_le (fun n=>by positivity) hPt
  refine ⟨hs,(Summable.tsum_le_tsum hPt hs (hgeo.mul_left _)).trans_eq ?_⟩
  rw [hgeo.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

end EulerLean.Patch.LocalExteriorCoefficientTimeC1
