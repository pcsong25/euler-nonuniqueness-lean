import EulerLean.Patch.SameCenteredWeightedVelocityDifference
import EulerLean.Patch.HierarchyExteriorGradient
import EulerLean.Patch.WienerPhysicalCentroid

/-!
# Actual two-center patch gradient differences

Source PDF pp.47--48, the order-one first row of (5.12). The two original
densities are represented AE by the SAME-radius actual small real high-mode
Wiener charts, honest outputs of the source graph factory. Their genuine
probability data and radius2a carriers are derived before any kernel rows.

An exact inverse-square calculation bounds the actual kernel gradient at
TWO separated endpoints by2/d^3 times their distance. No pole clearance
on an intervening segment or mean-value theorem through smaller sources
is used. Both original weighted gradient rows are integrable before the
actual canonical derivatives are subtracted and bounded.

Changing positions with the original source fixed and then changing its
centered graph gives the true original unshifted gradient difference.
The position factor is EXACTLY norm((x1-b1)-(x2-b2)), so a common physical
translation cancels. The graph term retains the literal weighted Wiener
distance with coefficient4224*a^2/ell^4; the position coefficient is
16/ell^3. The original signed circulation is arbitrary and retains absGamma.

This selected-slice spatial estimate assumes no velocity/derivative field
certificate, relative envelope, trajectory, phase or geometry callback.
It does not prove the finite hierarchy sums, original lower-patch initial
agreement, relative forcing closure, weighted(5.22), crossing or shooting.
No time regularity or change to the original source scales is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TwoCenterMaterialGradientDifference
open Set Filter MeasureTheory Euler KernelGradient WeightedWienerSpace WienerAreaChart CircularMultiplier
open scoped Topology
local notation "E" => Space ℤ

/-- Genuine endpoint operator bound from the exact inverse-square kernel. -/
theorem kernel_gradient_bound {d : ℝ} (hd : 0<d) {x y : Plane}
    (hx : d≤‖x‖) (hy : d≤‖y‖) :
    ‖gradient x-gradient y‖≤(2/d^3)*‖x-y‖ := by
  have hx0 : x≠0:=norm_pos_iff.mp (hd.trans_le hx)
  have hy0 : y≠0:=norm_pos_iff.mp (hd.trans_le hy)
  have hix : ‖(star x)⁻¹‖≤d⁻¹:=by
    rw [norm_inv,norm_star]
    exact inv_anti₀ hd hx
  have hiy : ‖(star y)⁻¹‖≤d⁻¹:=by
    rw [norm_inv,norm_star]
    exact inv_anti₀ hd hy
  have hid : ‖(star x)⁻¹-(star y)⁻¹‖≤‖x-y‖/d^2:=by
    rw [←dist_eq_norm,dist_inv_inv₀ (star_ne_zero.mpr hx0) (star_ne_zero.mpr hy0),
      dist_eq_norm,←star_sub,norm_star,norm_star,norm_star]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
      (by simpa only [pow_two] using mul_le_mul hx hy hd.le (norm_nonneg x))
  have he : gradient x-gradient y=antiLinear (-Complex.I*((star x)⁻¹^2-(star y)⁻¹^2)):=by
    rw [KernelGradient.gradient,KernelGradient.gradient,←antiLinear_sub]
    congr 1
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [he,norm_antiLinear,norm_mul,norm_neg,Complex.norm_I,one_mul,
    show (star x)⁻¹^2-(star y)⁻¹^2=((star x)⁻¹-(star y)⁻¹)*((star x)⁻¹+(star y)⁻¹) by ring,norm_mul]
  calc
    _≤(‖x-y‖/d^2)*(d⁻¹+d⁻¹):=mul_le_mul hid
      ((norm_add_le _ _).trans (add_le_add hix hiy)) (norm_nonneg _) (by positivity)
    _=(2/d^3)*‖x-y‖:=by field_simp;ring

/-- Both kernel/operator rows and actual derivatives precede the fixed-source bound. -/
theorem same_source_bound {μ : Plane→ℝ} (hμ : Integrable μ volume)
    (hpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass : (∫y:Plane,μ y)=1)
    {x x' : Plane} {d : ℝ} (hd : 0<d)
    (hsep : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖)
    (hsep' : ∀ᵐy∂(volume:Measure Plane),μ y≠0→d≤‖x'-y‖) :
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • kernel (x'-y)) volume ∧
    Integrable (fun y:Plane=>μ y • gradient (x'-y)) volume ∧
    Integrable (fun y:Plane=>μ y • (gradient (x-y)-gradient (x'-y))) volume ∧
    HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x-y)) x ∧
    HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x'-y)) x' ∧
    ‖fderiv ℝ (canonicalVelocity μ) x-fderiv ℝ (canonicalVelocity μ) x'‖≤(2/d^3)*‖x-x'‖ := by
  have hA:=HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass hd hsep
  have hB:=HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass hd hsep'
  have hI : Integrable (fun y:Plane=>μ y • (gradient (x-y)-gradient (x'-y))) volume:=by
    convert! hA.2.1.sub hB.2.1 using 1
    funext y
    simp only [smul_sub,Pi.sub_apply]
  have hEq : fderiv ℝ (canonicalVelocity μ) x-fderiv ℝ (canonicalVelocity μ) x'=
      ∫y:Plane,μ y • (gradient (x-y)-gradient (x'-y)):=by
    rw [hA.2.2.1.fderiv,hB.2.2.1.fderiv,←integral_sub hA.2.1 hB.2.1]
    simp only [smul_sub]
  have hPoint : ∀ᵐy∂(volume:Measure Plane),
      ‖μ y • (gradient (x-y)-gradient (x'-y))‖≤μ y*((2/d^3)*‖x-x'‖):=by
    filter_upwards [hpos,hsep,hsep'] with y hy hs hs'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy]
    by_cases hz : μ y=0
    · simp only [hz,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ hy
      simpa only [sub_sub_sub_cancel_right] using kernel_gradient_bound hd (hs hz) (hs' hz)
  refine ⟨hA.1,hA.2.1,hB.1,hB.2.1,hI,hA.2.2.1,hB.2.2.1,?_⟩
  rw [hEq]
  have hh:=norm_integral_le_of_norm_le (hμ.mul_const ((2/d^3)*‖x-x'‖)) hPoint
  simpa only [integral_mul_const,hmass,one_mul] using hh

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

/-- The original physical order-one source(5.12) comparison, with the true graph factor. -/
theorem gradient_bound_of_ae_charts {ρ β a ell : ℝ} (hρ : 0≤ρ) (hβ : 0≤β)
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
    ‖fderiv ℝ f x₁-fderiv ℝ k x₂‖≤|Γ| *((16/ell^3)*‖(x₁-b₁)-(x₂-b₂)‖+
      (4224*a^2/ell^4)*D) := by
  let f:=canonicalVelocity (fun y=>Γ*μ y)
  let k:=canonicalVelocity (fun y=>Γ*ν y)
  let D:=wienerNorm β 1 (coefficients (weight ρ 1) (g-h))
  let xa:=x₂+b₁-b₂
  have hAlign : xa-b₁=x₂-b₂:=by dsimp only [xa];abel
  have hBack : xa+b₂-b₁=x₂:=by dsimp only [xa];abel
  have hDis : x₁-xa=(x₁-b₁)-(x₂-b₂):=by dsimp only [xa];abel
  have hA:=profile_properties hρ ha b₁ g hg hgHigh hgReal hμ
  have hB:=profile_properties hρ ha b₂ h hh hhHigh hhReal hν
  have gap {b x : Plane} {ω : Plane→ℝ}
      (hω : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b (2*a)→ω y=0)
      (hx : ell≤‖x-b‖) : ∀ᵐy∂(volume:Measure Plane),ω y≠0→ell/2≤‖x-y‖:=by
    filter_upwards [hω] with y hy hn
    have hyB:y∈Metric.closedBall b (2*a):=by by_contra hout;exact hn (hy hout)
    have hyN:=Metric.mem_closedBall.mp hyB
    rw [dist_eq_norm] at hyN
    have hTri:=norm_sub_le_norm_sub_add_norm_sub x y b
    linarith only [hx,hyN,hTri,hfar]
  have hGap₁:=gap hA.2.2.2 hx₁
  have hGapA:=gap hA.2.2.2 (show ell≤‖xa-b₁‖ from hAlign ▸ hx₂)
  have hGap₂:=gap hB.2.2.2 hx₂
  obtain ⟨hK₁,hJ₁,_hKA,_hJA,_hJD,hD₁,hDA,hShift⟩:=
    same_source_bound hA.1 hA.2.1 hA.2.2.1 (half_pos hell) hGap₁ hGapA
  have hSecond:=HierarchyExteriorGradient.canonical_gradient_bound hB.1 hB.2.1 hB.2.2.1
    (half_pos hell) hGap₂
  have hScaleμ : f=Γ • canonicalVelocity μ:=by
    funext z
    simp only [f,canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]
  have hScaleν : k=Γ • canonicalVelocity ν:=by
    funext z
    simp only [k,canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]
  have hDΓ₁:DifferentiableAt ℝ f x₁:=by rw [hScaleμ];exact hD₁.differentiableAt.const_smul Γ
  have hDΓA:HasFDerivAt f (Γ • fderiv ℝ (canonicalVelocity μ) xa) xa:=by
    rw [hScaleμ]
    exact hDA.differentiableAt.hasFDerivAt.const_smul Γ
  have hDΓ₂:HasFDerivAt k (Γ • fderiv ℝ (canonicalVelocity ν) x₂) x₂:=by
    rw [hScaleν]
    exact hSecond.2.2.1.differentiableAt.hasFDerivAt.const_smul Γ
  have hShiftΓ : ‖fderiv ℝ f x₁-fderiv ℝ f xa‖≤
      |Γ| *((16/ell^3)*‖(x₁-b₁)-(x₂-b₂)‖):=by
    rw [hScaleμ,fderiv_const_smul_field]
    simp only [Pi.smul_apply]
    rw [←smul_sub,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hShift (abs_nonneg Γ)).trans_eq
    rw [hDis]
    congr 2
    field_simp
    ring
  have hOld:=SameCenteredWeightedVelocityDifference.bounds_of_ae_charts hρ hβ ha Γ b₁ b₂ b₁ xa
    (by rw [hAlign];exact hfar.trans hx₂) g h hg hh hgHigh hgReal hhHigh hhReal hSum hμ hν
  let u:=fun z:Plane=>f (z+b₁-b₁)-k (z+b₂-b₁)
  have hMove : HasFDerivAt (fun z:Plane=>z+b₂-b₁) (ContinuousLinearMap.id ℝ Plane) xa:=by
    convert! ((hasFDerivAt_id xa).add_const b₂).sub_const b₁ using 1
  have hShiftD : HasFDerivAt (fun z:Plane=>k (z+b₂-b₁))
      (Γ • fderiv ℝ (canonicalVelocity ν) x₂) xa:=by
    have hh:=hDΓ₂
    rw [←hBack] at hh
    simpa only [Function.comp_def,hBack,ContinuousLinearMap.comp_id] using hh.comp xa hMove
  have hDu : HasFDerivAt u (fderiv ℝ f xa-fderiv ℝ k x₂) xa:=by
    rw [hDΓA.fderiv,hDΓ₂.fderiv]
    convert! hDΓA.sub hShiftD using 1
    funext z
    simp only [u,add_sub_cancel_right,Pi.sub_apply]
  have hGraph : ‖fderiv ℝ f xa-fderiv ℝ k x₂‖≤|Γ| *((4224*a^2/ell^4)*D):=by
    have hBound:‖fderiv ℝ u xa‖≤|Γ| *(4224*a^2/‖xa-b₁‖^4)*D:=hOld.2.2.2.2.2.1
    rw [hDu.fderiv] at hBound
    apply hBound.trans
    have hD0:0≤D:=tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hRat:4224*a^2/‖xa-b₁‖^4≤4224*a^2/ell^4:=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hell 4)
        (pow_le_pow_left₀ hell.le (hAlign ▸ hx₂) 4)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat (abs_nonneg Γ)) hD0).trans_eq
      (by ring)
  have hiK₁:Integrable (fun y:Plane=>(Γ*μ y) • kernel (x₁-y)) volume:=by
    convert! hK₁.smul Γ using 1
    funext y
    exact mul_smul Γ (μ y) (kernel (x₁-y))
  have hiK₂:Integrable (fun y:Plane=>(Γ*ν y) • kernel (x₂-y)) volume:=by
    convert! hSecond.1.smul Γ using 1
    funext y
    exact mul_smul Γ (ν y) (kernel (x₂-y))
  have hiJ₁:Integrable (fun y:Plane=>(Γ*μ y) • gradient (x₁-y)) volume:=by
    convert! hJ₁.smul Γ using 1
    funext y
    exact mul_smul Γ (μ y) (gradient (x₁-y))
  have hiJ₂:Integrable (fun y:Plane=>(Γ*ν y) • gradient (x₂-y)) volume:=by
    convert! hSecond.2.1.smul Γ using 1
    funext y
    exact mul_smul Γ (ν y) (gradient (x₂-y))
  refine ⟨hiK₁,hiK₂,hiJ₁,hiJ₂,hDΓ₁,hDΓ₂.differentiableAt,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f x₁) (fderiv ℝ f xa) (fderiv ℝ k x₂)).trans
    ((add_le_add hShiftΓ hGraph).trans_eq (by ring))

end EulerLean.Patch.TwoCenterMaterialGradientDifference
