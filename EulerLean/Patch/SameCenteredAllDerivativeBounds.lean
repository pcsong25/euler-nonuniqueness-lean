/-
Every spatial derivative order of the SAME centered physical patch field,
source3.18. Genuine physical L1 sources and the SHARP9/8 carrier give
positive active-source clearance before actual off-source differentiation
and div/curl cancellation. The actual quadratic zero-order bound holds
already outside3a. A circle of radiusd/8 about every observerd>=4a stays
in this region, so primary Cauchy estimates give all REAL iterated Frechet
orders with the SAME |Gamma| a² graph-distance factor. No analytic,
all-order kernel, derivative or velocity-difference oracle is input.
-/
import EulerLean.Patch.RadialKernelInnerCarrier
import EulerLean.Patch.RadialPhysicalKernelIntegral
import EulerLean.Patch.ExteriorRealCauchyBounds
import EulerLean.Euler.OffSourceKernelDivCurl

noncomputable section
namespace EulerLean.Patch.SameCenteredAllDerivativeBounds
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart CircularMultiplier
open Euler.PlanarDivCurl Euler.PlanarConvection
open scoped Topology
local notation "E"=>Space ℤ

def field {ρ:ℝ} (hρ:0≤ρ) (a Γ:ℝ) (b:Plane) (g h:E) (x:Plane):Plane:=
  canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b
    (WienerRadialChart.radius hρ (coordinate hρ g)) y) x-
  canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b
    (WienerRadialChart.radius hρ (coordinate hρ h)) y) x

def derivativeConstant (n:ℕ):ℝ:=768*(n.factorial:ℝ)*8^n

theorem div_curl {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) (Γ:ℝ) (b:Plane) (g h:E)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64):
    let S:={x:Plane|2*a<‖x-b‖}
    DifferentiableOn ℝ (field hρ a Γ b g h) S ∧
      (∀x∈S,divergenceMap (fderiv ℝ (field hρ a Γ b g h) x)=0) ∧
      ∀x∈S,curlMap (fderiv ℝ (field hρ a Γ b g h) x)=0:=by
  have hPoint (f:E) (hf:‖f‖≤1/64) (x:Plane) (hx:2*a<‖x-b‖):=
    by
      let R:=WienerRadialChart.radius hρ (coordinate hρ f)
      have hRC:Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hρ f).continuous
      have hRU:Continuous (Function.uncurry (fun _:Unit=>R)):=hRC.comp continuous_snd
      have hDensityI:Integrable (TranslatedRadialDensityPath.density a b R) volume:=
        memLp_one_iff_integrable.mp (TranslatedRadialDensityPath.memLp (c:=fun _:Unit=>b) ha hRU () 1)
      have hω:Integrable (fun y=>Γ*TranslatedRadialDensityPath.density a b R y) volume:=hDensityI.const_mul Γ
      have hd:0<‖x-b‖-a*(9/8:ℝ):=by nlinarith only [hx,ha]
      have hSep:∀ᵐy:Plane∂volume,Γ*TranslatedRadialDensityPath.density a b R y≠0→
          ‖x-b‖-a*(9/8:ℝ)≤‖x-y‖:=Eventually.of_forall (fun y hy=>by
        have hyB:y∈Metric.closedBall b (a*(9/8:ℝ)):=by
          by_contra hn
          have hz:=WienerPhysicalCentroid.physical_carrier ha (fun θ=>(SharpRadialCarrier.radius_bounds hρ f hf θ).2) b y hn
          exact hy (by rw [hz,mul_zero])
        rw [Metric.mem_closedBall,dist_eq_norm] at hyB
        have ht:=norm_sub_le_norm_sub_add_norm_sub x y b
        linarith only [hyB,ht])
      exact OffSourceKernelDivCurl.hasFDerivAt_div_curl hω measurable_id.aemeasurable hd hSep
  have hDG (x:Plane) (hx:2*a<‖x-b‖):=
    (hPoint g hg x hx).2.1.differentiableAt
  have hDH (x:Plane) (hx:2*a<‖x-b‖):=
    (hPoint h hh x hx).2.1.differentiableAt
  have he:field hρ a Γ b g h=
      (fun z:Plane=>∫y:Plane,(Γ*TranslatedRadialDensityPath.density a b
        (WienerRadialChart.radius hρ (coordinate hρ g)) y) • kernel (z-id y))-
      (fun z:Plane=>∫y:Plane,(Γ*TranslatedRadialDensityPath.density a b
        (WienerRadialChart.radius hρ (coordinate hρ h)) y) • kernel (z-id y)):=rfl
  refine ⟨fun x hx=>(hDG x hx |>.sub (hDH x hx)).differentiableWithinAt,?_,?_⟩
  · intro x hx
    rw [he,fderiv_sub (hDG x hx) (hDH x hx),map_sub,(hPoint g hg x hx).2.2.1,
      (hPoint h hh x hx).2.2.1,sub_self]
  · intro x hx
    rw [he,fderiv_sub (hDG x hx) (hDH x hx),map_sub,(hPoint g hg x hx).2.2.2,
      (hPoint h hh x hx).2.2.2,sub_self]

theorem zero_order {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) (Γ:ℝ) (b:Plane) (g h:E)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hgr:WienerReality.reality g=g)
    (hhl:WienerProjections.low h=0) (hhr:WienerReality.reality h=h)
    {x:Plane} (hfar:3*a≤‖x-b‖):
    ‖field hρ a Γ b g h x‖≤|Γ| *(96*a^2/‖x-b‖^3)*‖g-h‖:=by
  have hRC (f:E):Continuous (WienerRadialChart.radius hρ (coordinate hρ f)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ f).continuous
  have hG:=RadialPhysicalKernelIntegral.canonical_eq_core ha (hRC g) b x
  have hH:=RadialPhysicalKernelIntegral.canonical_eq_core ha (hRC h) b x
  have hGI:=hG.1.smul Γ
  have hHI:=hH.1.smul Γ
  have hK:=RadialKernelInnerCarrier.kernel_difference hρ ha hfar g h hg hh hgl hgr hhl hhr
  have hScale (f:E):canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b
      (WienerRadialChart.radius hρ (coordinate hρ f)) y) x=
      Γ • canonicalVelocity (TranslatedRadialDensityPath.density a b
        (WienerRadialChart.radius hρ (coordinate hρ f))) x:=by
    simp only [canonicalVelocity,mul_smul,integral_smul]
  rw [field,hScale g,hScale h,←smul_sub,hG.2.2,hH.2.2,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hK.2.2 (abs_nonneg Γ)).trans_eq (by ring)

theorem all_orders {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) (Γ:ℝ) (b:Plane) (g h:E)
    (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:WienerProjections.low g=0) (hgr:WienerReality.reality g=g)
    (hhl:WienerProjections.low h=0) (hhr:WienerReality.reality h=h)
    {x:Plane} (hfar:4*a≤‖x-b‖) (n:ℕ):
    ContDiffAt ℝ (⊤:ℕ∞) (field hρ a Γ b g h) x ∧
      ‖iteratedFDeriv ℝ n (field hρ a Γ b g h) x‖≤
        derivativeConstant n*|Γ| *a^2/‖x-b‖^(n+3)*‖g-h‖:=by
  let d:=‖x-b‖
  have hd:0<d:=(by positivity : 0<4*a).trans_le hfar
  let S:Set Plane:={z|2*a<‖z-b‖}
  have hS:IsOpen S:=isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hB:Metric.closedBall x (d/8)⊆S:=by
    intro z hz
    have hzx:‖x-z‖≤d/8:=by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hz
    have hh:=norm_sub_le_norm_sub_add_norm_sub x z b
    change 2*a<‖z-b‖
    dsimp only [d] at hzx
    nlinarith only [hzx,hh,hfar,ha]
  have hProp:=div_curl hρ ha Γ b g h hg hh
  have hCircle (z:Plane) (hz:z∈Metric.sphere x (d/8)):
      ‖field hρ a Γ b g h z‖≤|Γ| *(96*a^2/(d/2)^3)*‖g-h‖:=by
    have hzx:‖x-z‖≤d/8:=by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using Metric.sphere_subset_closedBall hz
    have ht:=norm_sub_le_norm_sub_add_norm_sub x z b
    have h3:3*a≤‖z-b‖:=by dsimp only [d] at hzx;nlinarith only [hzx,ht,hfar,ha]
    have hHalf:d/2≤‖z-b‖:=by dsimp only [d] at hzx ⊢;linarith only [hzx,ht,norm_nonneg (x-b)]
    apply (zero_order hρ ha Γ b g h hg hh hgl hgr hhl hhr h3).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg Γ)
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hd) 3)
      (pow_le_pow_left₀ (half_pos hd).le hHalf 3)
  have hC:=ExteriorRealCauchyBounds.norm_iteratedFDeriv_le hS hProp.1 hProp.2.1 hProp.2.2
    (by positivity : 0<d/8) hB hCircle n
  refine ⟨hC.1,hC.2.trans_eq ?_⟩
  dsimp only [derivativeConstant,d]
  rw [div_pow,pow_add]
  field_simp
  ring_nf
  norm_num [inv_div]

end EulerLean.Patch.SameCenteredAllDerivativeBounds
