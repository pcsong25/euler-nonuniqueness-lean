import EulerLean.Patch.BootstrapWeightedTriangularForces

/-! Closed-interval Green bounds for the actual three signed differential equations.
The interior residual estimates suffice, including on a singleton interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAuxiliaryGreen
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapChartMaterial SourceNormalizationJetsC1 ReceiverFineWeightedIntegral CurrentWeightedDifferenceIntegral
open BootstrapReceiverComponentCaps BootstrapWeightedTriangularForces ReceiverMaterialSupremum
open private polynomial_row from EulerLean.Patch.ReceiverFineWeightedIntegral

private theorem collect {Mr Ccol W ε η b z:ℝ} (hr:0≤Mr) (hc:0≤Ccol) (hW:0≤W) (hε:0≤ε) (hb:0≤b) (hz:0≤z) :
    let Ce:=BootstrapQuietOffsetGrowth.coefficient
    let K:=1+16*Mr*W+4*Mr*(1+Ce)/lambda+4*Ccol/lambda
    4*(Ccol*z+Mr*((1+Ce)*b+η^2))/lambda+16*Mr*ε*W≤K*(ε+η^2+b+z) := by
  intro Ce K
  have hl:0≤lambda:=lambda_pos.le
  have he:0≤Ce:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hr':0≤4*Mr*(1+Ce)/lambda:=by positivity
  have hc':0≤4*Ccol/lambda:=by positivity
  have hR:4*Mr/lambda≤4*Mr*(1+Ce)/lambda:=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right he)) hl
  have hεK:16*Mr*W≤K:=by dsimp only [K];linarith only [hr',hc']
  have hVK:4*Mr*(1+Ce)/lambda≤K:=by dsimp only [K];linarith only [mul_nonneg (by positivity:(0:ℝ)≤16*Mr) hW,hc']
  have hcol:4*Ccol/lambda≤K:=by dsimp only [K];linarith only [mul_nonneg (by positivity:(0:ℝ)≤16*Mr) hW,hr']
  calc
    _=(16*Mr*W)*ε+(4*Mr/lambda)*η^2+(4*Mr*(1+Ce)/lambda)*b+(4*Ccol/lambda)*z:=by ring
    _≤K*ε+K*η^2+K*b+K*z:=add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hεK hε) (mul_le_mul_of_nonneg_right (hR.trans hVK) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right hVK hb)) (mul_le_mul_of_nonneg_right hcol hz)
    _=_:=by ring

/-- A fixed polynomial moment and prefactor work before every interval, level or history. -/
theorem rows {Mr Ccol:ℝ} (hMr:0≤Mr) (hCcol:0≤Ccol) :
    ∃K≥(1:ℝ),∀{q L te S:ℝ} {n N:ℕ} {v:Components} {a:ℝ→ℝ},
      0≤S → 0≤epsilon q L n → 0≤loss q L n S →
      ∀(Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Phases n),
      IntegralData q L te S n N Ω μ Φ → IntegrableOn a (Icc 0 S) →
      (∀s∈Icc (0:ℝ) S,lambda/2≤a s ∧ lambda/2≤ -stableCoefficient q L te n μ Φ s) →
      (∀s∈Ioo (0:ℝ) S,let w:=weight a s
        let M:=budget q L n S Mr v
        let Q:=(16*Mr*epsilon q L n)*(w*(1+s)^4)
        w*|actionForce q L te n N Ω μ Φ s|≤M+Q ∧ w*|stableForce q L te n N Ω μ Φ s|≤M+Q ∧
        w*|phaseForce q L te n N Ω μ Φ s|≤Ccol*shape v+M+Q) →
      let D:=actualDifference q L te n μ Φ
      let e:=epsilon q L n+(eta q L n)^2
      let b:=loss q L n S*total v
      ∀s∈Icc (0:ℝ) S,let w:=weight a s
        w*|(D s).1.1|≤|(D 0).1.1|+K*(e+b) ∧
        w*|(D s).1.2.2|≤|(D 0).1.2.2|+K*(e+b) ∧
        w*|(D s).2.1|≤|(D 0).2.1|+K*(e+b+shape v) := by
  obtain ⟨W,hW,green⟩:=polynomial_row lambda_pos 4
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  let K:=1+16*Mr*W+4*Mr*(1+Ce)/lambda+4*Ccol/lambda
  have he:0≤Ce:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hl:0<lambda:=lambda_pos
  have hK:1≤K:=by
    dsimp only [K]
    linarith only [show 0≤16*Mr*W by positivity,show 0≤4*Mr*(1+Ce)/lambda by positivity,show 0≤4*Ccol/lambda by positivity]
  refine ⟨K,hK,?_⟩
  intro q L te S n N v a hS hε hδ Ω μ Φ hInt hai hrates hprice
  dsimp only
  let D:=actualDifference q L te n μ Φ
  let A:=fun s=>(D s).1.1
  let V:=fun s=>(D s).1.2.2
  let P:=fun s=>(D s).2.1
  let d:=stableCoefficient q L te n μ Φ
  let FA:=actionForce q L te n N Ω μ Φ
  let FV:=stableForce q L te n N Ω μ Φ
  let FP:=phaseForce q L te n N Ω μ Φ
  let ε:=epsilon q L n
  let b:=loss q L n S*total v
  let e:=ε+(eta q L n)^2
  let M:=budget q L n S Mr v
  let Q:=16*Mr*ε
  have hs0:0≤shape v:=by dsimp only [shape];positivity
  have ht0:0≤total v:=by dsimp only [total];positivity
  have hb:0≤b:=mul_nonneg hδ ht0
  have hM:0≤M:=by
    change 0≤Mr*((1+Ce)*loss q L n S*total v+(eta q L n)^2)
    positivity
  have hQ:0≤Q:=by dsimp only [Q,ε];positivity
  obtain ⟨hAA,hVA,hPA,hBI,hAI,hVI,hPI,hd,_⟩:=hInt
  have hr:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hrates s (Ioo_subset_Icc_self hs)).1)
  have hd0:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),d s≤lambda/4:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with s hs
    have h:lambda/2≤ -d s:=(hrates s (Ioo_subset_Icc_self hs)).2
    linarith only [h,hl]
  have hzI:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hzB:∀ᵐ _ ∂((volume:Measure ℝ).restrict (Ioo 0 S)), (0:ℝ)≤lambda/4:=Eventually.of_forall fun _=>by positivity
  have hDA:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt A (0*A s+FA s) s:=by
    simpa only [zero_mul,zero_add] using hd.mono (fun _ h=>h.1)
  have hDP:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt P (0*P s+FP s) s:=by
    simpa only [zero_mul,zero_add] using hd.mono (fun _ h=>h.2.2)
  have act:=green hS hM hQ a (fun _=>0) A FA hai hzI hAA hAI hr hzB hDA (fun s hs=>(hprice s hs).1)
  have stab:=green hS hM hQ a d V FV hai hBI hVA hVI hr hd0 (hd.mono (fun _ h=>h.2.1)) (fun s hs=>(hprice s hs).2.1)
  have pha:=green hS (add_nonneg (mul_nonneg hCcol hs0) hM) hQ a (fun _=>0) P FP hai hzI hPA hPI hr hzB hDP
    (fun s hs=>(hprice s hs).2.2)
  have pay (z:ℝ) (hz:0≤z):4*(Ccol*z+M)/lambda+Q*W≤K*(e+b+z):=by
    have hh:=collect (η:=eta q L n) hMr hCcol hW.le hε hb hz
    simpa only [M,budget,b,Q,e,ε,Ce,K,mul_assoc] using hh
  have p0:4*M/lambda+Q*W≤K*(e+b):=by simpa only [mul_zero,zero_add,add_zero] using pay 0 le_rfl
  intro s hs
  exact ⟨(act s hs).trans (by linarith only [p0]),(stab s hs).trans (by linarith only [p0]),
    (pha s hs).trans (by linarith only [pay (shape v) hs0])⟩

end EulerLean.Patch.BootstrapAuxiliaryGreen
