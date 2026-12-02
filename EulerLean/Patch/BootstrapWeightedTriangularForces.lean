import EulerLean.Patch.BootstrapReceiverComponentCaps
import EulerLean.Patch.Proposition55

/-! Price the true action, stable and lifted-phase forcing at an interior point in
terms of the six actual weighted component suprema. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapWeightedTriangularForces
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapChartMaterial SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral
open BootstrapReceiverComponentCaps ReceiverFineResidualPrice SourcePhaseRateDifference
open private weighted_point from EulerLean.Patch.MaterialReceiverComparisonBound
open private three_columns from EulerLean.Patch.ReceiverFineWeightedIntegral

def loss (q L:ℝ) (n:ℕ) (S:ℝ) : ℝ := (2+S)*(ReferenceBox.width q L n+(positionRatio q L n)^2)

def budget (q L:ℝ) (n:ℕ) (S Mr:ℝ) (v:ReceiverMaterialSupremum.Components) : ℝ :=
  Mr*((1+BootstrapQuietOffsetGrowth.coefficient)*loss q L n S*total v+(eta q L n)^2)

private theorem columns {a b c A U V R w X Y Z K:ℝ} (hw:0≤w) (hK:0≤K)
    (hc:|a|+|b|+|c|≤K) (hA:w*|A|≤X) (hU:w*|U|≤Y) (hV:w*|V|≤Z) :
    w*|a*A+b*U+c*V+R|≤K*(X+Y+Z)+w*|R| := by
  have hcol:=three_columns hK (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hw (abs_nonneg _))
    (mul_nonneg hw (abs_nonneg _)) hc hA hU hV
  have hh:|a*A+b*U+c*V+R|≤|a*A|+|b*U|+|c*V|+|R|:=
    (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  rw [abs_mul,abs_mul,abs_mul] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hw,hcol]

theorem at_time {q L te s S Mr Ccol w:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n} {v:ReceiverMaterialSupremum.Components}
    (h3:3≤q) (hL:Real.log 8≤L) (hte:0≤te) (he:te/tau q L n≤1) (hs:s∈Icc (0:ℝ) S)
    (hMr:0≤Mr) (hCcol:0≤Ccol) (hw:0≤w) (hw1:w≤1) :
    let τ:=tau q L n
    let t:=time te τ s
    let μ:=canonicalTags h
    let Ω:=fun b=>(h.evolution b).vorticity
    let D:=actualDifference q L te n μ Φ s
    let x:=positionRatio q L n
    let ξ:=‖x⁻¹ • D.2.2‖
    let p:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) t
    let El:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
    let M:=budget q L n S Mr v
    let Q:=(16*Mr*epsilon q L n)*(w*(1+s)^4)
    BootstrapReceiverTriangularBounds.Auxiliary h B Mr n Φ G te s →
    |coefficientA (p 1).1 (p 0).1|+|coefficientU (p 1).1 (p 0).1|+|coefficientV (p 1).1 (p 0).1|≤Ccol →
    ξ≤1 → w*ξ≤total v → w*(‖D‖+El)≤total v →
    w*|D.1.1|≤v.action → w*|D.1.2.1|≤v.expanding → w*|D.1.2.2|≤v.stable →
    w*|actionForce q L te n N Ω μ Φ s|≤M+Q ∧ w*|stableForce q L te n N Ω μ Φ s|≤M+Q ∧
    w*|phaseForce q L te n N Ω μ Φ s|≤Ccol*shape v+M+Q := by
  intro τ t μ Ω D x ξ p El M Q haux hcol hx hwX hwD hA hU hV
  let ε:=epsilon q L n
  let η:=eta q L n
  let box:=ReferenceBox.width q L n
  let age:=t/τ
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  let P:=BootstrapTriangularPrice.feedback box x Ce age ξ ‖D‖ El η
  let Fv:=stableForce q L te n N Ω μ Φ s
  let Fa:=actionForce q L te n N Ω μ Φ s
  let Rp:=(phaseTerms q L t n N Ω μ Φ).1
  have hτ:0<τ:=tau_pos q L n
  have hage:0≤age:=div_nonneg (add_nonneg hte (mul_nonneg hτ.le hs.1)) hτ.le
  have ht:age=te/τ+s:=by dsimp only [age,t,time];field_simp
  have hε:0≤ε:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hb:0≤box:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hCap:1+age≤2+S:=by rw [ht];linarith only [he,hs.2]
  have hx1:x^2≤1:=pow_le_one₀ (positionRatio_pos q L n).le ((positionRatio_le_one_eighth h3 hL n).trans (by norm_num))
  have hbound:=weighted_point (K:=1) zero_le_one BootstrapQuietOffsetGrowth.coefficient_pos.le hb
    (sq_nonneg x) hx1 hage hCap (norm_nonneg _) hx (sq_nonneg η) hw hw1 hwD hwX (by
      change P≤1*P
      rw [one_mul])
  have hM:w*P≤(1+Ce)*loss q L n S*total v+η^2:=by
    exact hbound.trans_eq (by dsimp only [loss,box,x,Ce];ring)
  have hpow:(1+age)^4≤16*(1+s)^4:=by
    have hbase:1+age≤2*(1+s):=by rw [ht];linarith only [he,hs.1]
    have hh:=pow_le_pow_left₀ (add_nonneg zero_le_one hage) hbase 4
    simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num] using hh
  have hsum:|Fv|+|Fa|+|Rp|≤Mr*(P+ε*(1+age)^4):=haux
  have htotal:w*(|Fv|+|Fa|+|Rp|)≤M+Q:=by
    have hpow':=mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hw hMr) hε)
    dsimp only [M,budget,Q] at *
    nlinarith only [mul_le_mul_of_nonneg_left hsum hw,mul_le_mul_of_nonneg_left hM hMr,hpow']
  have hc:=columns (A:=D.1.1) (U:=D.1.2.1) (V:=D.1.2.2) (R:=Rp) hw hCcol hcol hA hU hV
  refine ⟨?_,?_,?_⟩
  · change w*|Fa|≤_
    nlinarith only [htotal,mul_nonneg hw (abs_nonneg Fv),mul_nonneg hw (abs_nonneg Rp)]
  · change w*|Fv|≤_
    nlinarith only [htotal,mul_nonneg hw (abs_nonneg Fa),mul_nonneg hw (abs_nonneg Rp)]
  · apply hc.trans
    change Ccol*shape v+w*|Rp|≤_
    nlinarith only [htotal,mul_nonneg hw (abs_nonneg Fv),mul_nonneg hw (abs_nonneg Fa)]

end EulerLean.Patch.BootstrapWeightedTriangularForces
