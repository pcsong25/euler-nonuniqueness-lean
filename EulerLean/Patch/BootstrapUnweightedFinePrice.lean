import EulerLean.Patch.BootstrapUnweightedFineGreen

/-! The printed pre-absorption prices, including the fifth power from the quartic
source in a neutral integral and the independent order-one phase columns. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnweightedFinePrice
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum
open BootstrapReceiverComponentCaps BootstrapWeightedTriangularForces
open OriginalUnweightedFineFeedback (auxiliary deltaFine)
open BootstrapUnweightedFineGreen (source)

def coefficient (Mr Ccol:ℝ) : ℝ :=
  2+2*Mr*(1+BootstrapQuietOffsetGrowth.coefficient)+17*Mr+Ccol

theorem one_le {Mr Ccol:ℝ} (hMr:0≤Mr) (hc:0≤Ccol) : 1≤coefficient Mr Ccol:=by
  have he:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  unfold coefficient
  linarith only [show 0≤2*Mr*(1+BootstrapQuietOffsetGrowth.coefficient) by positivity,hMr,hc]

theorem collect {q L S Mr Ccol h A₀ V₀ P₀:ℝ} {n:ℕ} (v:Components) (hS:0≤S)
    (hr:0≤Mr) (hc:0≤Ccol) (hε:0≤epsilon q L n) (hbox:0≤ReferenceBox.width q L n)
    (hu:(v.expanding:ℝ)≤h) (hδ:deltaFine (coefficient Mr Ccol) q L n S≤1) :
    let T:=1+S
    let e:=epsilon q L n+(eta q L n)^2
    let R:=source q L n S Mr v
    let K:=coefficient Mr Ccol
    let δ:=deltaFine K q L n S
    let Y:ℝ:=auxiliary v
    (v.action:ℝ)≤A₀+S*R → (v.stable:ℝ)≤V₀+R/(lambda/2) →
    (v.angle:ℝ)≤P₀+S*(Ccol*shape v+R) →
    (v.action:ℝ)+v.stable≤A₀+V₀+K*e*T^5+δ*(h+Y+v.angle+v.impulse) ∧
    (v.angle:ℝ)≤P₀+K*T*(h+Y)+K*e*T^5+δ*(Y+v.angle+v.impulse) := by
  intro T e R K δ Y hA hV hP
  let σ:=ReferenceBox.width q L n+(positionRatio q L n)^2
  let ε:=epsilon q L n
  let η:=eta q L n
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  let F:=h+Y+v.angle+v.impulse
  have he:0≤Ce:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hT1:1≤T:=le_add_of_nonneg_right hS
  have hT:0≤T:=zero_le_one.trans hT1
  have hσ:0≤σ:=add_nonneg hbox (sq_nonneg _)
  have hv:0≤total v:=by dsimp only [total,shape];positivity
  have hY:0≤Y:=(auxiliary v).coe_nonneg
  have hh:0≤h:=v.expanding.coe_nonneg.trans hu
  have hshape:0≤shape v:=by dsimp only [shape];positivity
  have hK:1≤K:=one_le hr hc
  have hδ₀:0≤δ:=by change 0≤K*T^2*σ;positivity
  have hKT:2*Mr*(1+Ce)≤K:=by dsimp only [K,coefficient,Ce];linarith only [hr,hc]
  have hKE:17*Mr≤K:=by dsimp only [K,coefficient];linarith only [show 0≤2*Mr*(1+Ce) by positivity,hc]
  have hKC:1+Ccol≤K:=by dsimp only [K,coefficient];linarith only [show 0≤2*Mr*(1+Ce) by positivity,hr]
  have hF:total v≤F:=(BootstrapUnweightedReceiverCaps.size hu).1
  have hs:shape v≤h+Y:=(BootstrapUnweightedReceiverCaps.size hu).2
  have hR:0≤R:=by
    change 0≤Mr*((1+Ce)*((2+S)*σ)*total v+η^2)+16*Mr*ε*T^4
    positivity
  have hST:T*(2+S)≤2*T^2:=by
    have bound:2+S≤2*T:=by dsimp only [T];linarith only [hS]
    nlinarith only [mul_le_mul_of_nonneg_left bound hT]
  have hSmall:T*Mr*((1+Ce)*((2+S)*σ)*total v)≤δ*F:=by
    calc
      _=(Mr*(1+Ce))*((T*(2+S))*σ)*total v:=by ring
      _≤(Mr*(1+Ce))*((2*T^2)*σ)*F:=by gcongr
      _=(2*Mr*(1+Ce))*T^2*σ*F:=by ring
      _≤δ*F:=by
        change _≤K*T^2*σ*F
        gcongr
  have hT5:1≤T^5:=one_le_pow₀ hT1
  have hTle:T≤T^5:=by simpa only [pow_one] using pow_le_pow_right₀ hT1 (by decide:1≤5)
  have hexp:T*(Mr*η^2)+T*(16*Mr*ε*T^4)≤K*e*T^5:=by
    have hm:=mul_le_mul_of_nonneg_left hTle (mul_nonneg hr (sq_nonneg η))
    have ha:Mr≤K:=by linarith only [hKE,hr]
    have hb:16*Mr≤K:=by linarith only [hKE,hr]
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg η)) (pow_nonneg hT 5)
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hε) (pow_nonneg hT 5)
    dsimp only [e,ε,η] at *
    nlinarith only [hm,h1,h2]
  have hcost:T*R≤K*e*T^5+δ*F:=by
    change T*(Mr*((1+Ce)*((2+S)*σ)*total v+η^2)+16*Mr*ε*T^4)≤_
    nlinarith only [hSmall,hexp]
  have hlam:1≤lambda/2:=by
    have hx:1≤Real.sqrt 2:=Real.one_le_sqrt.mpr (by norm_num)
    unfold lambda
    linarith only [hx]
  have hVr:R/(lambda/2)≤R:=div_le_self hR hlam
  have hSl:S*R≤T*R:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hR
  have hPC:S*(Ccol*shape v)≤Ccol*T*(h+Y):=by
    calc
      _=Ccol*(S*shape v):=by ring
      _≤Ccol*(T*(h+Y)):=mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left zero_le_one) hs hshape hT) hc
      _=_:=by ring
  have hdt:δ*h≤T*(h+Y):=(mul_le_of_le_one_left hh hδ).trans
    ((le_add_of_nonneg_right hY).trans (le_mul_of_one_le_left (add_nonneg hh hY) hT1))
  have hcols:(1+Ccol)*T*(h+Y)≤K*T*(h+Y):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hT) (add_nonneg hh hY)
  refine ⟨?_,?_⟩
  · have hRV:=hV.trans (add_le_add le_rfl hVr)
    have hsum:=add_le_add hA hRV
    dsimp only [T,F] at hcost
    nlinarith only [hsum,hcost]
  · dsimp only [F] at hcost
    nlinarith only [hP,hPC,hSl,hcost,hdt,hcols]

end EulerLean.Patch.BootstrapUnweightedFinePrice
