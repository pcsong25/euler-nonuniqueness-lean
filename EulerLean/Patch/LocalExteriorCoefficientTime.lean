/-
Actual local exterior Taylor-coefficient time jets, source PDF85 (7.17).
Compact-circle continuity supplies a genuine local integrable derivative
majorant before differentiation. The original field is smooth only on
its provided open neighborhood. A genuinely C1 center supplies the
material spatial-Jacobian jet; no second center derivative is needed.

The circle functional is identified with the ACTUAL Taylor coefficient
at the moving center by real divergence/curl zero and true translation
of iterated complex derivatives. Physical-time differentiation followed
by the eta^2 core clock gives the exact eta^(n+4) coefficient jet and a
true weighted derivative sum bounded by4*eta^4*B. Only the material-DV
bound on the SAME physical circle is used. No global smooth moving-frame
extension, forcing derivative, graph/centroid ODE or Lemma3.4 is assumed.
-/
import EulerLean.Patch.ExteriorCoefficientTime

noncomputable section
namespace EulerLean.Patch.LocalExteriorCoefficientTime
open Set Filter MeasureTheory Metric Complex ExteriorCoefficientTime
open scoped Topology Interval

theorem hasDerivAt_compact_integral {I:Set ℝ} (hI:IsOpen I) {F D:ℝ→Angle→ℂ}
    (hF:ContinuousOn F.uncurry (I ×ˢ univ)) (hD:ContinuousOn D.uncurry (I ×ˢ univ))
    (hd:∀s∈I,∀θ,HasDerivAt (fun τ=>F τ θ) (D s θ) s) {t:ℝ} (ht:t∈I):
    Integrable (F t) (volume.comap Subtype.val) ∧
    Integrable (D t) (volume.comap Subtype.val) ∧
    HasDerivAt (fun s=>∫θ:Angle,F s θ ∂(volume.comap Subtype.val))
      (∫θ:Angle,D t θ ∂(volume.comap Subtype.val)) t := by
  let μ:Measure Angle:=volume.comap Subtype.val
  let : IsFiniteMeasureOnCompacts μ:=IsFiniteMeasureOnCompacts.comap'
    (volume:Measure ℝ) (continuous_subtype_val:Continuous (Subtype.val:Angle→ℝ))
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  let : IsFiniteMeasure μ:=inferInstance
  have hcF (s:ℝ) (hs:s∈I):Continuous (F s):=
    hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  have hcD:Continuous (D t):=
    hD.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨ht,mem_univ _⟩)
  have hi:Integrable (F t) μ:=(hcF t ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨U,hU,B,hUI,hB⟩:=hD.exists_bound_nhds_of_isCompact hI isCompact_univ ht
  have hh:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) hU
    (by filter_upwards [hI.mem_nhds ht] with s hs; exact (hcF s hs).aestronglyMeasurable)
    hi hcD.aestronglyMeasurable
    (Eventually.of_forall (fun θ s hs=>hB s hs θ (mem_univ _))) (integrable_const B)
    (Eventually.of_forall (fun θ s hs=>hd s (hUI hs) θ))
  exact ⟨hi,hh.1,hh.2⟩

theorem hasDerivAt_coefficient {I:Set ℝ} (hI:IsOpen I) {G D:ℝ→Plane→Plane}
    {R:ℝ} (hR:0<R)
    (hG:ContinuousOn G.uncurry (I ×ˢ closedBall (0:Plane) R))
    (hD:ContinuousOn D.uncurry (I ×ˢ closedBall (0:Plane) R))
    (hd:∀s∈I,∀z∈closedBall (0:Plane) R,HasDerivAt (fun τ=>G τ z) (D s z) s)
    {t:ℝ} (ht:t∈I) (n:ℕ):
    HasDerivAt (fun s=>ExteriorCoefficientTime.coefficient R n (G s))
      (ExteriorCoefficientTime.coefficient R n (D t)) t := by
  have hn (θ:ℝ):circleMap 0 R θ≠0:=by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero,abs_of_pos hR]
    exact hR.ne'
  let w:ℝ→ℂ:=fun θ=>deriv (circleMap 0 R) θ*(1/(circleMap 0 R θ)^(n+1))
  have hw:Continuous w:=by
    simp only [w,deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).mul
      (continuous_const.div ((continuous_circleMap 0 R).pow _) (fun θ=>pow_ne_zero _ (hn θ)))
  have hmap:Continuous (fun p:ℝ×Angle=>(p.1,circleMap 0 R p.2)):=
    continuous_fst.prodMk ((continuous_circleMap 0 R).comp (continuous_subtype_val.comp continuous_snd))
  have hmem (θ:Angle):circleMap 0 R θ∈closedBall (0:Plane) R:=by
    rw [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_pos hR]
  have hw':Continuous (fun p:ℝ×Angle=>w p.2):=
    hw.comp (continuous_subtype_val.comp continuous_snd)
  let Fθ:ℝ→Angle→ℂ:=fun s θ=>w θ*G s (circleMap 0 R θ)
  let Dθ:ℝ→Angle→ℂ:=fun s θ=>w θ*D s (circleMap 0 R θ)
  have hFθ:ContinuousOn Fθ.uncurry (I ×ˢ univ):=hw'.continuousOn.mul
    (hG.comp hmap.continuousOn (fun p hp=>⟨hp.1,hmem p.2⟩))
  have hDθ:ContinuousOn Dθ.uncurry (I ×ˢ univ):=hw'.continuousOn.mul
    (hD.comp hmap.continuousOn (fun p hp=>⟨hp.1,hmem p.2⟩))
  have hi:=hasDerivAt_compact_integral hI hFθ hDθ
    (fun s hs θ=>(hd s hs _ (hmem θ)).const_mul (w θ)) ht
  have heq (F:Plane→Plane):
      (∫θ:Angle,w θ*F (circleMap 0 R θ) ∂(volume.comap Subtype.val))=
        ∮z in C(0,R),(1/z^(n+1))*F z:=by
    rw [←ExteriorCoefficientTime.integral_compact_eq_circle]
    apply integral_congr_ae
    filter_upwards [] with θ
    simp only [w,smul_eq_mul,mul_assoc]
  have hh:=((hi.2.2.const_mul ((2*Real.pi*Complex.I:ℂ)⁻¹)).const_mul (((n+1:ℕ):ℂ)⁻¹))
  have hj:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh
  simpa only [Fθ,Dθ,heq,ExteriorCoefficientTime.coefficient] using! hj

def centeredGradient (V:ℝ→Plane→Plane) (b:ℝ→Plane) (s:ℝ) (z:Plane):Plane:=
  star (MaterialStreamHessian.spatialJacobian V.uncurry (s,b s+z) (1:Plane))

def centeredMaterialGradient (V:ℝ→Plane→Plane) (b:ℝ→Plane) (s:ℝ) (z:Plane):Plane:=
  star (MaterialStreamHessian.materialJacobian V.uncurry (deriv b s) (s,b s+z) (1:Plane))

theorem gradient_data {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane} (hb:ContDiffOn ℝ 1 b I)
    {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S) {R:ℝ}
    (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S):
    ContinuousOn (centeredGradient V b).uncurry (I ×ˢ closedBall (0:Plane) R) ∧
    ContinuousOn (centeredMaterialGradient V b).uncurry (I ×ˢ closedBall (0:Plane) R) ∧
    ∀s∈I,∀z∈closedBall (0:Plane) R,
      HasDerivAt (fun τ=>centeredGradient V b τ z) (centeredMaterialGradient V b s z) s := by
  let p:ℝ×Plane→ℝ×Plane:=fun q=>(q.1,b q.1+q.2)
  have hp:ContinuousOn p (I ×ˢ closedBall (0:Plane) R):=
    continuousOn_fst.prodMk ((hb.continuousOn.comp continuousOn_fst (fun _ h=>h.1)).add continuousOn_snd)
  have hpS:MapsTo p (I ×ˢ closedBall (0:Plane) R) S:=fun q h=>hTube q.1 h.1 q.2 h.2
  have hJ:=SourceExteriorNormRegularity.contDiffOn_spatialJacobian hS hV
  have hJc:ContinuousOn (fun q=>MaterialStreamHessian.spatialJacobian V.uncurry (p q))
      (I ×ˢ closedBall (0:Plane) R):=hJ.continuousOn.comp hp hpS
  have hDJc:ContinuousOn (fun q=>fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (p q))
      (I ×ˢ closedBall (0:Plane) R):=
    (hJ.continuousOn_fderiv_of_isOpen hS (by simp)).comp hp hpS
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
    ((hJ.contDiffAt (hS.mem_nhds (hTube s hs z hz))).differentiableAt (by simp)).hasFDerivAt
  have hAlong:HasDerivAt (fun τ=>MaterialStreamHessian.spatialJacobian V.uncurry (τ,b τ+z))
      (fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (s,b s+z) (1,deriv b s)) s:=
    by simpa only [Function.comp_def] using! hj.comp_hasDerivAt s hps
  have hd:HasDerivAt (fun τ=>MaterialStreamHessian.spatialJacobian V.uncurry (τ,b τ+z) (1:Plane))
      (fderiv ℝ (MaterialStreamHessian.spatialJacobian V.uncurry) (s,b s+z) (1,deriv b s) (1:Plane)) s:=
    by simpa only [map_zero,add_zero] using! hAlong.clm_apply (hasDerivAt_const s (1:Plane))
  convert! Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd using 1

theorem coefficient_eq_centered_taylor {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane}
    (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,Euler.PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R:ℝ} (hR:0<R) (hball:closedBall b R⊆S) (n:ℕ):
    ExteriorCoefficientTime.coefficient R n (fun z=>star (fderiv ℝ V (b+z) (1:Plane)))=
      ExteriorTaylorCoefficients.coefficient V b (n+1) := by
  let S':Set Plane:=(fun z:Plane=>b+z)⁻¹' S
  have hS':IsOpen S':=hS.preimage (continuous_const.add continuous_id)
  have hV':DifferentiableOn ℝ (fun z:Plane=>V (b+z)) S':=
    hV.comp ((differentiable_const b).add differentiable_id).differentiableOn (fun _ h=>h)
  have hball':closedBall (0:Plane) R⊆S':=by
    intro z hz
    apply hball
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hd:∀z,fderiv ℝ (fun y:Plane=>V (b+y)) z=fderiv ℝ V (b+z):=fun z=>fderiv_comp_add_left b
  have hh:=ExteriorCoefficientTime.coefficient_eq_taylor hS' hV'
    (fun z hz=>by rw [hd]; exact hdiv _ hz) (fun z hz=>by rw [hd]; exact hcurl _ hz) hR hball' n
  simp only [hd] at hh
  have ht:ExteriorTaylorCoefficients.coefficient (fun z:Plane=>V (b+z)) 0 (n+1)=
      ExteriorTaylorCoefficients.coefficient V b (n+1):=by
    have hi:=congrFun (iteratedDeriv_comp_const_add (n+1) (fun z:Plane=>star (V z)) b) 0
    simpa only [ExteriorTaylorCoefficients.coefficient,add_zero] using
      congrArg (fun z:Plane=>star z/((n+1).factorial:ℂ)) hi
  exact hh.trans ht

theorem hasDerivAt_taylor_coefficient {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap
      (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap
      (fderiv ℝ (V p.1) p.2)=0)
    {R:ℝ} (hR:0<R) (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S)
    {t:ℝ} (ht:t∈I) (n:ℕ):
    HasDerivAt (fun s=>ExteriorTaylorCoefficients.coefficient (V s) (b s) (n+1))
      (ExteriorCoefficientTime.coefficient R n (centeredMaterialGradient V b t)) t := by
  have hdata:=gradient_data hI hb hS hV hTube
  have hd:=hasDerivAt_coefficient hI hR hdata.1 hdata.2.1 hdata.2.2 ht n
  have he (s:ℝ) (hs:s∈I):ExteriorCoefficientTime.coefficient R n (centeredGradient V b s)=
      ExteriorTaylorCoefficients.coefficient (V s) (b s) (n+1):=by
    let U:Set Plane:=(fun x:Plane=>(s,x))⁻¹' S
    have hU:IsOpen U:=hS.preimage (continuous_const.prodMk continuous_id)
    have hVs:ContDiffOn ℝ (⊤:ℕ∞) (V s) U:=hV.comp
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
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
    (hdiv:∀p∈S,Euler.PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hcurl:∀p∈S,Euler.PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R:ℝ} (hR:0<R) (hTube:∀s∈I,∀z∈closedBall (0:Plane) R,(s,b s+z)∈S)
    (η ζ:ℝ) (hζ:η^2*ζ∈I) (n:ℕ):
    HasDerivAt (fun s=>ExteriorTaylorCoefficients.normalizedCoefficient η
      (V (η^2*s)) (b (η^2*s)) (n+1))
      ((η:ℂ)^(n+4)*ExteriorCoefficientTime.coefficient R n
        (centeredMaterialGradient V b (η^2*ζ))) ζ := by
  have hd:=hasDerivAt_taylor_coefficient hI hb hS hV hdiv hcurl hR hTube hζ n
  have ht:HasDerivAt (fun s:ℝ=>η^2*s) (η^2) ζ:=by
    simpa only [mul_one,id_eq] using! (hasDerivAt_id ζ).const_mul (η^2)
  have hh:=(hd.scomp ζ ht).const_mul ((η:ℂ)^(n+2))
  convert! hh using 1
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring

theorem normalized_derivative_sum {I:Set ℝ} (hI:IsOpen I) {b:ℝ→Plane}
    (hb:ContDiffOn ℝ 1 b I) {S:Set (ℝ×Plane)} (hS:IsOpen S) {V:ℝ→Plane→Plane}
    (hV:ContDiffOn ℝ (⊤:ℕ∞) V.uncurry S)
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
    rw [(hasDerivAt_normalized_coefficient hI hb hS hV hdiv hcurl hR hTube η ζ hζ n).deriv,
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

end EulerLean.Patch.LocalExteriorCoefficientTime
