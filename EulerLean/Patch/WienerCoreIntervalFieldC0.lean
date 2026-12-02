import EulerLean.Patch.RadialCoreFieldC0Regularity
import EulerLean.Patch.WienerCoreIntervalField

/-!
# Actual mean and core field on the original eta-squared clock

The SAME small real high-mode chart proves actual radius continuity,
radius bounds and unit mass. Closed-time scalar-carrier data and actual
spatial gradient/Hessian continuity give the genuine core mean/field
continuity, finite speed and Osgood law through the original physical
clock tau=eta^2*s. All observation radii and bounds are conclusions.

No time derivative, prescribed mean, field bound, density path, flow,
transport or normal equation is supplied. The spatially smooth prescribed
stream is kept fixed throughout. Source PDF pp.82--86.
-/

noncomputable section
namespace EulerLean.Patch.WienerCoreIntervalFieldC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open scoped Topology ContDiff
local notation "E" => Space ℤ

private theorem chart_data {A:Type*} [TopologicalSpace A] {ρ:ℝ} (hρ:0<ρ)
    {g:A→E} (hg:Continuous g) (hsmall:∀a,‖g a‖≤1/1024)
    (hreal:∀a,WienerReality.reality (g a)=g a) (hhigh:∀a,low (g a)=0):
    let R:=fun a θ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g a)) θ
    Continuous (Function.uncurry R) ∧ (∀a θ,R a θ≤2) ∧
      ∀a,(∫y:Plane,RadialAreaCentroid.density (R a) y)=1 := by
  have hs (a:A):‖g a‖≤1/64:=(hsmall a).trans (by norm_num)
  exact ⟨WienerCoreFieldRegularity.continuous_radius hρ hg
      (fun a=>(hsmall a).trans_lt (by norm_num)),
    fun a θ=>(WienerRadiusGeometry.radius_bounds hρ.le (g a) (hs a) θ).2,
    fun a=>(WienerAreaChartGeometry.unit_mass hρ.le (g a) (hs a) (hhigh a) (hreal a)).2⟩

theorem properties {ρ T η:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
    {g:ℝ→E} (hg:ContinuousOn g (Icc 0 T))
    (hsmall:∀t∈Icc (0:ℝ) T,‖g t‖≤1/1024)
    (hreal:∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t)
    (hhigh:∀t∈Icc (0:ℝ) T,low (g t)=0)
    {P:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,P (τ,x)=0)
    (hP:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>P (τ,x)))
    (hPD:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>P (p.1,x)) p.2)
      (Icc (0:ℝ) (η^2*T) ×ˢ univ))
    (hPH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>P (p.1,x))) p.2)
      (Icc (0:ℝ) (η^2*T) ×ˢ univ))
    {c:ℝ→Plane} (hc:ContinuousOn c (Icc 0 T)) (ε:ℝ):
    ContinuousOn (WienerCoreIntervalField.mean hρ.le η P g c) (Icc 0 T) ∧
    ContinuousOn (Function.uncurry (WienerCoreIntervalField.field hρ.le η ε P g c))
      (Icc 0 T ×ˢ univ) ∧
    ∃U≥0,∃Ao>0,∃C≥0,1+4*U*T=Ao ∧
      (∀t∈Icc (0:ℝ) T,∀y,‖WienerCoreIntervalField.field hρ.le η ε P g c t y‖≤U) ∧
      (∀t∈Icc (0:ℝ) T,‖WienerCoreIntervalField.mean hρ.le η P g c t‖≤U) ∧
      ∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤3*Ao→
        ‖WienerCoreIntervalField.field hρ.le η ε P g c t x-
          WienerCoreIntervalField.field hρ.le η ε P g c t y‖≤
            C*Osgood.osgoodModulus (3*Ao) ‖x-y‖ := by
  let Time:=Icc (0:ℝ) T
  have hCoef:Continuous (fun t:Time=>g t):=continuousOn_iff_continuous_domRestrict.mp hg
  have hCenter:Continuous (fun t:Time=>c t):=continuousOn_iff_continuous_domRestrict.mp hc
  have hClock:Continuous (fun t:Time=>η^2*(t:ℝ)):=continuous_const.mul continuous_subtype_val
  have hRange (t:Time):η^2*(t:ℝ)∈Icc (0:ℝ) (η^2*T):=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,
      mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)⟩
  obtain ⟨hR,hRhi,hMass⟩:=chart_data hρ hCoef
    (fun t=>hsmall t t.property) (fun t=>hreal t t.property) (fun t=>hhigh t t.property)
  have hh:=RadialCoreFieldC0Regularity.compact_stream_properties hR hRhi hMass
    hK hs hP hPD hPH hClock hRange hCenter hη ε
  obtain ⟨hMean,hField,U,hU,C,hCo,hSpeed,hMB,hMod⟩:=hh
  have hm:ContinuousOn (WienerCoreIntervalField.mean hρ.le η P g c) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hMean
  have hf:ContinuousOn (Function.uncurry (WienerCoreIntervalField.field hρ.le η ε P g c))
      (Icc 0 T ×ˢ univ):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let incl : (Icc (0:ℝ) T ×ˢ (univ:Set Plane))→Time×Plane:=
      fun p=>((⟨p.1.1,p.2.1⟩:Time),p.1.2)
    have hi:Continuous incl:=by fun_prop
    have hComp:=hField.comp hi
    apply hComp.congr
    intro p
    rfl
  let Ao:ℝ:=1+4*U*T
  have hAo:1≤Ao:=by dsimp only [Ao];nlinarith [mul_nonneg hU hT]
  refine ⟨hm,hf,U,hU,Ao,zero_lt_one.trans_le hAo,C,hCo,rfl,?_,?_,?_⟩
  · intro t ht y
    exact hSpeed ⟨t,ht⟩ y
  · intro t ht
    exact hMB ⟨t,ht⟩
  · intro t ht x y hxy
    exact hMod (3*Ao) (by linarith only [hAo]) ⟨t,ht⟩ x y hxy

end EulerLean.Patch.WienerCoreIntervalFieldC0
