/-
The literal core clock and original closed time interval in the actual
small selected-chart field. All qualitative field/mean hypotheses needed
by the angular boundary construction are DERIVED from the original
coefficient/center continuity and physical compact smooth stream.
The finite observation scale is chosen as 1+4UT after these genuine
qualitative bounds. No core field, mean continuity, speed/Osgood estimate,
transport, time derivative or contour equation is assumed.
-/
import EulerLean.Patch.WienerCoreFieldRegularity

noncomputable section
namespace EulerLean.Patch.WienerCoreIntervalField
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open scoped Topology ContDiff
local notation "E" => Space ℤ

def radius {ρ:ℝ} (hρ:0≤ρ) (g:ℝ→E) (t θ:ℝ):ℝ :=
  WienerRadialChart.radius hρ (coordinate hρ (g t)) θ

def mean {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (P:ℝ×Plane→ℝ) (g:ℝ→E) (c:ℝ→Plane):ℝ→Plane :=
  RadialPatchMeanContinuity.mean (radius hρ g)
    (RadialCoreFieldRegularity.regular η P (fun s=>η^2*s) c)

def field {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (P:ℝ×Plane→ℝ) (g:ℝ→E) (c:ℝ→Plane):ℝ→Plane→Plane :=
  RadialCoreFieldRegularity.field ε (radius hρ g)
    (RadialCoreFieldRegularity.regular η P (fun s=>η^2*s) c)

theorem properties {ρ T η:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
    {g:ℝ→E} (hg:ContinuousOn g (Icc 0 T))
    (hsmall:∀t∈Icc (0:ℝ) T,‖g t‖≤1/1024)
    (hreal:∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t)
    (hhigh:∀t∈Icc (0:ℝ) T,low (g t)=0)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {c:ℝ→Plane} (hc:ContinuousOn c (Icc 0 T)) (ε:ℝ):
    ContinuousOn (mean hρ.le η P g c) (Icc 0 T) ∧
    ContinuousOn (Function.uncurry (field hρ.le η ε P g c)) (Icc 0 T ×ˢ univ) ∧
    ∃U≥0,∃Ao>0,∃C≥0,1+4*U*T=Ao ∧
      (∀t∈Icc (0:ℝ) T,∀y,‖field hρ.le η ε P g c t y‖≤U) ∧
      (∀t∈Icc (0:ℝ) T,‖mean hρ.le η P g c t‖≤U) ∧
      ∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤3*Ao→
        ‖field hρ.le η ε P g c t x-field hρ.le η ε P g c t y‖≤C*Osgood.osgoodModulus (3*Ao) ‖x-y‖ := by
  let Time:=Icc (0:ℝ) T
  have hG:Continuous (fun t:Time=>g t):=continuousOn_iff_continuous_domRestrict.mp hg
  have hC:Continuous (fun t:Time=>c t):=continuousOn_iff_continuous_domRestrict.mp hc
  have hClock:Continuous (fun t:Time=>η^2*(t:ℝ)):=continuous_const.mul continuous_subtype_val
  have hh:=WienerCoreFieldRegularity.core_properties hρ hG (fun t=>hsmall t t.property)
    (fun t=>hreal t t.property) (fun t=>hhigh t t.property) hP hcP hClock hC hη ε
  dsimp only at hh
  obtain ⟨hMean,hField,U,hU,C,hCo,hSpeed,hMB,hMod⟩:=hh
  have hm:ContinuousOn (mean hρ.le η P g c) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hMean
  have hf:ContinuousOn (Function.uncurry (field hρ.le η ε P g c)) (Icc 0 T ×ˢ univ):=by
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

end EulerLean.Patch.WienerCoreIntervalField
