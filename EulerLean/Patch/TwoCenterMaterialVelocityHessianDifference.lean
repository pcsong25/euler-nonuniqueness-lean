import EulerLean.Patch.TwoCenterMaterialGradientDifference
import EulerLean.Patch.SeparatedCanonicalDifference
import EulerLean.Foundation.KernelSecondDifference
import EulerLean.Patch.HierarchyExteriorHessian

/-!
# Two-center canonical velocity and Hessian comparisons

Source: PDF pp.47--48, the orders zero and two in (5.12). The order-one
comparison is the separate frozen `TwoCenterMaterialGradientDifference`.
Both densities are genuine AE representatives of SAME-radius Wiener patches.
Their probability and radius-2a carriers are derived before any kernel bound.

The position comparison uses endpoint inverse-distance algebra, so no segment
between the observations is required to avoid the pole. The graph comparison
keeps the literal weighted norm of g-h. At order two, original off-source
operator rows are integrable and identify the genuine canonical Hessian before
subtraction; the shifted gradient identity holds on an actual neighborhood
before its derivative is transferred. Signed circulation is arbitrary.

This is a static component estimate. It asserts no time derivative, relative
hierarchy envelope, source (5.22), or stopped-history/construction conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TwoCenterMaterialVelocityHessianDifference
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open WeightedWienerSpace WienerAreaChart CircularMultiplier
open scoped Topology
local notation "E" => Space ℤ

-- Make the canonical nested operator-space structures explicit for Bochner
-- integration. These are the ordinary continuous-linear-map normed structures.
local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

private theorem profile_properties {ρ a : ℝ} (hρ : 0≤ρ) (ha : 0<a)
    (b : Plane) (g : E) (hg : ‖g‖≤1/64)
    (hHigh : WienerProjections.low g=0) (hReal : WienerReality.reality g=g)
    {μ : Plane→ℝ} (hμ : μ=ᵐ[volume] TranslatedRadialDensityPath.density a b
      (WienerRadialChart.radius hρ (coordinate hρ g))) :
    Integrable μ volume ∧ (∀ᵐx∂(volume:Measure Plane),0≤μ x) ∧
      (∫x:Plane,μ x)=1 ∧
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b (2*a)→μ x=0 := by
  let R:=WienerRadialChart.radius hρ (coordinate hρ g)
  have hR : Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hJoint : Continuous (Function.uncurry (fun _ : Unit=>R)):=hR.comp continuous_snd
  have hI:=memLp_one_iff_integrable.mp
    (TranslatedRadialDensityPath.memLp (c:=fun _ : Unit=>b) ha hJoint () 1)
  have hMass: (∫x:Plane,TranslatedRadialDensityPath.density a b R x)=1:=
    (TranslatedRadialDensityPath.integral_density (c:=fun _ : Unit=>b) ha hJoint ()).trans
      (WienerAreaChartGeometry.unit_mass hρ g hg hHigh hReal).2
  have hPos (x:Plane):0≤TranslatedRadialDensityPath.density a b R x:=by
    rw [TranslatedRadialDensityPath.density_eq]
    apply mul_nonneg (sq_nonneg _)
    exact Set.indicator_nonneg (fun _ _=>inv_nonneg.mpr Real.pi_pos.le) _
  refine ⟨hI.congr hμ.symm,hμ.mono (fun x hx=>hx.symm ▸ hPos x),
    (integral_congr_ae hμ).trans hMass,?_⟩
  filter_upwards [hμ] with x hx hn
  rw [hx]
  exact WienerPhysicalCentroid.physical_carrier ha
    (fun θ=>(WienerRadiusGeometry.radius_bounds hρ g hg θ).2) b x
    (by simpa only [mul_comm] using hn)

private theorem carrier_gap {a ell : ℝ} (hfar : 4*a≤ell) {b x : Plane} {μ : Plane→ℝ}
    (hμ : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b (2*a)→μ y=0)
    (hx : ell≤‖x-b‖) : ∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖ := by
  filter_upwards [hμ] with y hy hn
  have hyB:y∈Metric.closedBall b (2*a):=by by_contra hout;exact hn (hy hout)
  have hyN:=Metric.mem_closedBall.mp hyB
  rw [dist_eq_norm] at hyN
  have hTri:=norm_sub_le_norm_sub_add_norm_sub x y b
  linarith only [hx,hyN,hTri,hfar]

private theorem hessian_integral {μ : Plane→ℝ} (hμ : Integrable μ volume)
    {x : Plane} {d : ℝ} (hd : 0<d)
    (hsep : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖) :
    Integrable (fun y:Plane=>μ y • secondOperator (x-y)) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity μ)) (∫y:Plane,μ y • secondOperator (x-y)) x := by
  have hH:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hμ aemeasurable_id hd hsep
  simp only [id_eq] at hH
  let L : (Plane→L[ℝ]Plane)→L[ℝ](Plane→L[ℝ](Plane→L[ℝ]Plane)):=
    (ContinuousLinearMap.compL ℝ Plane Plane (Plane→L[ℝ]Plane)) antiLinearMap
  have hI : Integrable (fun y:Plane=>μ y • secondOperator (x-y)) volume:=by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integrable_comp hH.1
  have hEq : (∫y:Plane,μ y • secondOperator (x-y))=
      antiLinearMap.comp (∫y:Plane,μ y • antiLinear (2*Complex.I/(star (x-y))^3)):=by
    simpa only [L,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using L.integral_comp_comm hH.1
  exact ⟨hI,hEq.symm ▸ hH.2⟩

/-- One actual probability source at two separated endpoints. The integral
rows and genuine Hessian identities precede the 6/d^4 comparison. -/
theorem same_source_hessian_bound {μ : Plane→ℝ} (hμ : Integrable μ volume)
    (hpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass : (∫y:Plane,μ y)=1)
    {x x' : Plane} {d : ℝ} (hd : 0<d)
    (hsep : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖)
    (hsep' : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x'-y‖) :
    Integrable (fun y:Plane=>μ y • secondOperator (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • secondOperator (x'-y)) volume ∧
    Integrable (fun y:Plane=>μ y • (secondOperator (x-y)-secondOperator (x'-y))) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity μ)) (∫y:Plane,μ y • secondOperator (x-y)) x ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity μ)) (∫y:Plane,μ y • secondOperator (x'-y)) x' ∧
    ‖fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x-
      fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x'‖≤(6/d^4)*‖x-x'‖ := by
  have hA:=hessian_integral hμ hd hsep
  have hB:=hessian_integral hμ hd hsep'
  have hI : Integrable (fun y:Plane=>μ y • (secondOperator (x-y)-secondOperator (x'-y))) volume:=by
    convert! hA.1.sub hB.1 using 1
    funext y
    simp only [smul_sub,Pi.sub_apply]
  have hEq : fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x-
      fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x'=
      ∫y:Plane,μ y • (secondOperator (x-y)-secondOperator (x'-y)):=by
    rw [hA.2.fderiv,hB.2.fderiv,←integral_sub hA.1 hB.1]
    simp only [smul_sub]
  have hPoint : ∀ᵐy∂(volume:Measure Plane),
      ‖μ y • (secondOperator (x-y)-secondOperator (x'-y))‖≤μ y*((6/d^4)*‖x-x'‖):=by
    filter_upwards [hpos,hsep,hsep'] with y hy hs hs'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy]
    by_cases hz : μ y=0
    · simp only [hz,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ hy
      simpa only [sub_sub_sub_cancel_right] using
        KernelSecondDifference.norm_secondOperator_sub_le hd (hs hz) (hs' hz)
  refine ⟨hA.1,hB.1,hI,hA.2,hB.2,?_⟩
  rw [hEq]
  have hh:=norm_integral_le_of_norm_le (hμ.mul_const ((6/d^4)*‖x-x'‖)) hPoint
  simpa only [integral_mul_const,hmass,one_mul] using hh

/-- Order zero in the first row of (5.12), with genuine original K/DK rows
and differentiability. The position factor is 4/ell^2 and the SAME-a graph
factor is 4224*a^2/ell^3. -/
theorem velocity_bound_of_ae_charts {ρ β a ell : ℝ} (hρ : 0≤ρ) (hβ : 0≤β)
    (ha : 0<a) (hell : 0<ell) (hfar : 4*a≤ell) (Γ : ℝ)
    (b₁ b₂ x₁ x₂ : Plane) (hx₁ : ell≤‖x₁-b₁‖) (hx₂ : ell≤‖x₂-b₂‖)
    (g h : E) (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h)
    (hSum : Summable (fun m=>weight β 1 m*‖coefficients (weight ρ 1) (g-h) m‖))
    {μ ν : Plane→ℝ}
    (hμ : μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hρ (coordinate hρ g)))
    (hν : ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hρ (coordinate hρ h))) :
    let f:=canonicalVelocity (fun y=>Γ*μ y)
    let k:=canonicalVelocity (fun y=>Γ*ν y)
    let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • gradient (x₂-y)) volume ∧
    DifferentiableAt ℝ f x₁ ∧ DifferentiableAt ℝ k x₂ ∧
    ‖f x₁-k x₂‖≤|Γ| *((4/ell^2)*‖(x₁-b₁)-(x₂-b₂)‖+(4224*a^2/ell^3)*D) := by
  let f:=canonicalVelocity (fun y=>Γ*μ y)
  let k:=canonicalVelocity (fun y=>Γ*ν y)
  let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
  let xa:=x₂+b₁-b₂
  have hAlign : xa-b₁=x₂-b₂:=by dsimp only [xa];abel
  have hBack : xa+b₂-b₁=x₂:=by dsimp only [xa];abel
  have hDis : x₁-xa=(x₁-b₁)-(x₂-b₂):=by dsimp only [xa];abel
  have hA:=profile_properties hρ ha b₁ g hg hgHigh hgReal hμ
  have hGap₁:=carrier_gap hfar hA.2.2.2 hx₁
  have hGapA:=carrier_gap hfar hA.2.2.2 (show ell≤‖xa-b₁‖ from hAlign ▸ hx₂)
  have hSource:=SeparatedCanonicalDifference.bound hA.1 hA.2.1 hA.2.2.1
    (half_pos hell) (half_pos hell) hGap₁ hGapA
  have hScaleμ : f=Γ • canonicalVelocity μ:=by
    funext z
    simp only [f,canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]
  have hShift : ‖f x₁-f xa‖≤|Γ| *((4/ell^2)*‖(x₁-b₁)-(x₂-b₂)‖):=by
    rw [hScaleμ]
    simp only [Pi.smul_apply,←smul_sub,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hSource.2.2.2.2 (abs_nonneg Γ)).trans_eq
    rw [hDis]
    congr 1
    field_simp
    ring
  have hOld:=SameCenteredWeightedVelocityDifference.bounds_of_ae_charts hρ hβ ha Γ b₁ b₂ b₁ xa
    (by rw [hAlign];exact hfar.trans hx₂) g h hg hh hgHigh hgReal hhHigh hhReal hSum hμ hν
  have hGraph : ‖f xa-k x₂‖≤|Γ| *((4224*a^2/ell^3)*D):=by
    have hBound:‖f xa-k x₂‖≤|Γ| *(4224*a^2/‖xa-b₁‖^3)*D:=by
      simpa only [add_sub_cancel_right,hBack] using hOld.2.2.2.2.1
    apply hBound.trans
    have hD0:0≤D:=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hRat:4224*a^2/‖xa-b₁‖^3≤4224*a^2/ell^3:=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hell 3)
        (pow_le_pow_left₀ hell.le (hAlign ▸ hx₂) 3)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat (abs_nonneg Γ)) hD0).trans_eq
      (by ring)
  have hData:=TwoCenterMaterialGradientDifference.gradient_bound_of_ae_charts
    hρ hβ ha hell hfar Γ b₁ b₂ x₁ x₂ hx₁ hx₂ g h hg hh hgHigh hgReal hhHigh hhReal hSum hμ hν
  refine ⟨hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,hData.2.2.2.2.1,hData.2.2.2.2.2.1,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (f x₁) (f xa) (k x₂)).trans
    ((add_le_add hShift hGraph).trans_eq (by ring))

private theorem differentiable_near {μ : Plane→ℝ} (hμ : Integrable μ volume)
    {x : Plane} {d : ℝ} (hd : 0<d)
    (hsep : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖) :
    ∀ᶠz in 𝓝 x,DifferentiableAt ℝ (canonicalVelocity μ) z := by
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
  have hGap : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d/2≤‖z-y‖:=by
    filter_upwards [hsep] with y hy hn
    have hzN:=Metric.mem_ball.mp hz
    rw [dist_eq_norm,norm_sub_rev] at hzN
    have hTri:=norm_sub_le_norm_sub_add_norm_sub x z y
    linarith only [hy hn,hzN,hTri]
  exact (OffSourceKernelIntegral.hasFDerivAt hμ aemeasurable_id (half_pos hd) hGap).2.2.differentiableAt

/-- Order two in the first row of (5.12), with actual full operator rows and
genuine first/second differentiability of the original canonical fields.
The position factor is 96/ell^4 and the graph factor is 8448*a^2/ell^5. -/
theorem hessian_bound_of_ae_charts {ρ β a ell : ℝ} (hρ : 0≤ρ) (hβ : 0≤β)
    (ha : 0<a) (hell : 0<ell) (hfar : 4*a≤ell) (Γ : ℝ)
    (b₁ b₂ x₁ x₂ : Plane) (hx₁ : ell≤‖x₁-b₁‖) (hx₂ : ell≤‖x₂-b₂‖)
    (g h : E) (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64)
    (hgHigh : WienerProjections.low g=0) (hgReal : WienerReality.reality g=g)
    (hhHigh : WienerProjections.low h=0) (hhReal : WienerReality.reality h=h)
    (hSum : Summable (fun m=>weight β 1 m*‖coefficients (weight ρ 1) (g-h) m‖))
    {μ ν : Plane→ℝ}
    (hμ : μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hρ (coordinate hρ g)))
    (hν : ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hρ (coordinate hρ h))) :
    let f:=canonicalVelocity (fun y=>Γ*μ y)
    let k:=canonicalVelocity (fun y=>Γ*ν y)
    let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • gradient (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • secondOperator (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • secondOperator (x₂-y)) volume ∧
    DifferentiableAt ℝ f x₁ ∧ DifferentiableAt ℝ k x₂ ∧
    DifferentiableAt ℝ (fderiv ℝ f) x₁ ∧ DifferentiableAt ℝ (fderiv ℝ k) x₂ ∧
    ‖fderiv ℝ (fderiv ℝ f) x₁-fderiv ℝ (fderiv ℝ k) x₂‖≤
      |Γ| *((96/ell^4)*‖(x₁-b₁)-(x₂-b₂)‖+(8448*a^2/ell^5)*D) := by
  let f:=canonicalVelocity (fun y=>Γ*μ y)
  let k:=canonicalVelocity (fun y=>Γ*ν y)
  let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
  let xa:=x₂+b₁-b₂
  let c:=b₂-b₁
  have hAlign : xa-b₁=x₂-b₂:=by dsimp only [xa];abel
  have hBack : xa+c=x₂:=by dsimp only [xa,c];abel
  have hDis : x₁-xa=(x₁-b₁)-(x₂-b₂):=by dsimp only [xa];abel
  have hA:=profile_properties hρ ha b₁ g hg hgHigh hgReal hμ
  have hB:=profile_properties hρ ha b₂ h hh hhHigh hhReal hν
  have hGap₁:=carrier_gap hfar hA.2.2.2 hx₁
  have hGapA:=carrier_gap hfar hA.2.2.2 (show ell≤‖xa-b₁‖ from hAlign ▸ hx₂)
  have hGap₂:=carrier_gap hfar hB.2.2.2 hx₂
  obtain ⟨hI₁,_hIA,_hID,hD₁,hDA,hShift⟩:=same_source_hessian_bound
    hA.1 hA.2.1 hA.2.2.1 (half_pos hell) hGap₁ hGapA
  have hSecond:=hessian_integral hB.1 (half_pos hell) hGap₂
  have hScaleμ : f=Γ • canonicalVelocity μ:=by
    funext z
    simp only [f,canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]
  have hScaleν : k=Γ • canonicalVelocity ν:=by
    funext z
    simp only [k,canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]
  have hHD₁ : DifferentiableAt ℝ (fderiv ℝ f) x₁:=by
    rw [hScaleμ,fderiv_const_smul_field]
    exact hD₁.differentiableAt.const_smul Γ
  have hHDA : DifferentiableAt ℝ (fderiv ℝ f) xa:=by
    rw [hScaleμ,fderiv_const_smul_field]
    exact hDA.differentiableAt.const_smul Γ
  have hHD₂ : DifferentiableAt ℝ (fderiv ℝ k) x₂:=by
    rw [hScaleν,fderiv_const_smul_field]
    exact hSecond.2.differentiableAt.const_smul Γ
  have hShiftΓ : ‖fderiv ℝ (fderiv ℝ f) x₁-fderiv ℝ (fderiv ℝ f) xa‖≤
      |Γ| *((96/ell^4)*‖(x₁-b₁)-(x₂-b₂)‖):=by
    rw [hScaleμ,fderiv_const_smul_field,fderiv_const_smul_field]
    simp only [Pi.smul_apply]
    rw [←smul_sub,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hShift (abs_nonneg Γ)).trans_eq
    rw [hDis]
    congr 2
    field_simp
    ring
  have hOld:=SameCenteredWeightedVelocityDifference.bounds_of_ae_charts hρ hβ ha Γ b₁ b₂ b₁ xa
    (by rw [hAlign];exact hfar.trans hx₂) g h hg hh hgHigh hgReal hhHigh hhReal hSum hμ hν
  let u:=fun z:Plane=>f z-k (z+c)
  have hNear₁ : ∀ᶠz in 𝓝 xa,DifferentiableAt ℝ f z:=by
    filter_upwards [differentiable_near hA.1 (half_pos hell) hGapA] with z hz
    rw [hScaleμ]
    exact hz.const_smul Γ
  have hNear₂ : ∀ᶠz in 𝓝 x₂,DifferentiableAt ℝ k z:=by
    filter_upwards [differentiable_near hB.1 (half_pos hell) hGap₂] with z hz
    rw [hScaleν]
    exact hz.const_smul Γ
  have hTend : Tendsto (fun z:Plane=>z+c) (𝓝 xa) (𝓝 x₂):=by
    rw [←hBack]
    exact (continuousAt_id.add_const c).tendsto
  have hGradEq : fderiv ℝ u=ᶠ[𝓝 xa](fun z=>fderiv ℝ f z-fderiv ℝ k (z+c)):=by
    filter_upwards [hNear₁,hTend.eventually hNear₂] with z hz hkz
    change fderiv ℝ (f-(fun z=>k (z+c))) z=_
    rw [fderiv_sub hz ((differentiableAt_comp_add_right c).mpr hkz),fderiv_comp_add_right]
  have hMove : HasFDerivAt (fun z:Plane=>z+c) (ContinuousLinearMap.id ℝ Plane) xa:=
    (hasFDerivAt_id xa).add_const c
  have hShiftH : HasFDerivAt (fun z=>fderiv ℝ k (z+c)) (fderiv ℝ (fderiv ℝ k) x₂) xa:=by
    have hh:=hHD₂.hasFDerivAt
    rw [←hBack] at hh
    simpa only [Function.comp_def,hBack,ContinuousLinearMap.comp_id] using hh.comp xa hMove
  have hDu : HasFDerivAt (fderiv ℝ u)
      (fderiv ℝ (fderiv ℝ f) xa-fderiv ℝ (fderiv ℝ k) x₂) xa:=by
    have hh:=hHDA.hasFDerivAt.sub hShiftH
    exact hh.congr_of_eventuallyEq hGradEq
  have hGraph : ‖fderiv ℝ (fderiv ℝ f) xa-fderiv ℝ (fderiv ℝ k) x₂‖≤
      |Γ| *((8448*a^2/ell^5)*D):=by
    have hUeq : (fun z=>f (z+b₁-b₁)-k (z+b₂-b₁))=u:=by
      funext z
      dsimp only [u,c]
      rw [add_sub_cancel_right,add_sub_assoc]
    have hBound : ‖fderiv ℝ (fderiv ℝ u) xa‖≤|Γ| *(8448*a^2/‖xa-b₁‖^5)*D:=by
      rw [←hUeq]
      exact hOld.2.2.2.2.2.2
    rw [hDu.fderiv] at hBound
    apply hBound.trans
    have hD0:0≤D:=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hRat:8448*a^2/‖xa-b₁‖^5≤8448*a^2/ell^5:=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hell 5)
        (pow_le_pow_left₀ hell.le (hAlign ▸ hx₂) 5)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat (abs_nonneg Γ)) hD0).trans_eq
      (by ring)
  have hRows:=TwoCenterMaterialGradientDifference.gradient_bound_of_ae_charts
    hρ hβ ha hell hfar Γ b₁ b₂ x₁ x₂ hx₁ hx₂ g h hg hh hgHigh hgReal hhHigh hhReal hSum hμ hν
  have hi₁ : Integrable (fun y:Plane=>(Γ*μ y) • secondOperator (x₁-y)) volume:=by
    convert! hI₁.smul Γ using 1
    funext y
    exact mul_smul Γ (μ y) (secondOperator (x₁-y))
  have hi₂ : Integrable (fun y:Plane=>(Γ*ν y) • secondOperator (x₂-y)) volume:=by
    convert! hSecond.1.smul Γ using 1
    funext y
    exact mul_smul Γ (ν y) (secondOperator (x₂-y))
  refine ⟨hRows.1,hRows.2.1,hRows.2.2.1,hRows.2.2.2.1,hi₁,hi₂,
    hRows.2.2.2.2.1,hRows.2.2.2.2.2.1,hHD₁,hHD₂,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ f) x₁)
    (fderiv ℝ (fderiv ℝ f) xa) (fderiv ℝ (fderiv ℝ k) x₂)).trans
    ((add_le_add hShiftΓ hGraph).trans_eq (by ring))

end EulerLean.Patch.TwoCenterMaterialVelocityHessianDifference
