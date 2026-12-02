import EulerLean.Patch.HierarchyNthSourceMeanVelocityC1
import EulerLean.Patch.HierarchyNthSourceMeanShapeCorrectionC1

/-!
# Actual fine-source unsigned centroid average on the original clock

Source printed51. Actual receiving charts give Q=2, then exact unsigned
shape restoration is combined with the genuine mean-point row. BOTH
physical variance sums remain literal; no source-n chart, graph, current
variance cap or receiving patch-average assertion is input or conclusion.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceCentroidAverageC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth
open HierarchyNthSourceGradientClock HierarchyAlignedPositions
open CanonicalSpatialRescaling
open scoped ENNReal Topology

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hMargin:Scales.h L/2≤δ)
    {k n:ℕ} (hkn:k<n) {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0):
    let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
    let c:=fun h m=>SourceRigidResidual.mean (b h m)
    let y:=fun h m i=>normalizedPosition q L b h m i
    let P:=‖alignedCenterDifference L b n k‖
    let Q:=∑i:Fin 4,‖y 0 n i-y 1 n i‖
    let V:=varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let u:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ h m i t) n
    let A:=fun h=>SourceRigidResidual.mean (fun i=>u h (b h k i))
    let E:=fun h=>A h-u h (c h k)
    ∀p:Fin 2→Parameters,(∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=inverseTuple (p h))→
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ h m i t x) ∧ (∫x:Plane,μ h m i t x)=1 ∧
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ h m i t) x • x) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h i,Integrable (fun x:Plane=>μ h n i t x*‖x-center (μ h n i t)‖^2) volume ∧
      0≤variance (μ h n i t)) ∧
    (∀h i,‖y h k i‖≤2) ∧ (∑i:Fin 4,‖y 0 k i‖^2)≤16 ∧
    (Scales.tau q L n/Scales.R L k)*‖E 1-E 0‖≤
      96*Scales.tau q L n*Scales.h L^Scales.beta q*P+
      8*Scales.tau q L n*Scales.h L^Scales.beta q*‖y 1 k-y 0 k‖+
      6*Scales.positionRatio q L n^3*Q+352*Scales.eta q L n^2*V ∧
    (Scales.tau q L n/Scales.R L k)*‖A 0-A 1‖≤
      160*Scales.tau q L n*Scales.h L^Scales.beta q*P+
      8*Scales.tau q L n*Scales.h L^Scales.beta q*‖y 1 k-y 0 k‖+
      10*Scales.positionRatio q L n^3*Q+480*Scales.eta q L n^2*V:=by
  dsimp only
  classical
  let b:=HierarchyAlignedSourceQuantitiesC1.configuration μ t
  let c:=fun h m=>SourceRigidResidual.mean (b h m)
  let y:=fun h m i=>normalizedPosition q L b h m i
  let P:=‖alignedCenterDifference L b n k‖
  let Q:=∑i:Fin 4,‖y 0 n i-y 1 n i‖
  let V:=varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let u:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ h m i t) n
  let A:=fun h=>SourceRigidResidual.mean (fun i=>u h (b h k i))
  let E:=fun h=>A h-u h (c h k)
  let R:=Scales.R L k
  let d:=Scales.d q L k
  let dn:=Scales.d q L n
  let a:=Scales.a q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let J:=∑i:Fin 4,‖y 0 k i‖^2
  let D:=‖y 1 k-y 0 k‖
  let Sd:=∑l:Fin 4,‖(c 0 k-b 0 n l)-(c 1 k-b 1 n l)‖
  let Sv:=(∑l:Fin 4,variance (μ 0 n l t))+(∑l:Fin 4,variance (μ 1 n l t))
  intro p hp hξ hChart
  have hPoint:=HierarchyNthSourceMeanVelocityC1.at_time hq hL hScale hδ hδmax hkn hnN
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier
  have hTaylor:=HierarchyNthSourceMeanShapeCorrectionC1.at_time hq hL hδmax hMargin hkn hnN
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier p hp hξ hChart
  have hR:0<R:=Scales.R_pos L k
  have hd:0<d:=Scales.d_pos q L k
  have hdn:0<dn:=Scales.d_pos q L n
  have ha:0<a:=Scales.a_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hVarI (h:Fin 2) (i:Fin 4):
      Integrable (fun x:Plane=>μ h n i t x*‖x-center (μ h n i t)‖^2) volume:=by
    fin_cases h
    · exact (hPoint.2.2.2.2.1.1 i).2.2.1
    · exact (hPoint.2.2.2.2.1.1 i).2.2.2.1
  have hY:∀h i,‖y h k i‖≤2:=hTaylor.2.1
  have hJ: J≤16:=by
    calc
      _≤∑i:Fin 4,(4:ℝ):=Finset.sum_le_sum fun i _=>by
        have hh:=pow_le_pow_left₀ (norm_nonneg (y 0 k i)) (hY 0 i) 2
        norm_num only [show (2:ℝ)^2=4 by norm_num] at hh
        exact hh
      _=16:=by norm_num
  have hVar (h:Fin 2) (i:Fin 4):0≤variance (μ h n i t):=by
    apply integral_nonneg_of_ae
    filter_upwards [(hPoint.1 h n (hnN h) i).2.2.1] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hSv:0≤Sv:=add_nonneg (Finset.sum_nonneg fun i _=>hVar 0 i)
    (Finset.sum_nonneg fun i _=>hVar 1 i)
  have hV:0≤V:=div_nonneg hSv (sq_nonneg a)
  have hQ:0≤Q:=Finset.sum_nonneg fun i _=>norm_nonneg _
  have hP:0≤P:=norm_nonneg _
  have hJ0:0≤J:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hr:0≤d/R:=div_nonneg hd.le hR.le
  have hrUpper:d/R≤1/8:=Scales.positionRatio_le_one_eighth hq hL k
  have hrSq:(d/R)^2≤1/64:=by
    have hh:=pow_le_pow_left₀ hr hrUpper 2
    norm_num only [div_pow,one_pow,show (8:ℝ)^2=64 by norm_num] at hh
    simpa only [div_pow] using hh
  have hrJ:(d/R)^2*J≤1/4:=
    (mul_le_mul hrSq hJ hJ0 (by norm_num)).trans_eq (by norm_num)
  have haV:a^2*V=Sv:=by
    dsimp only [V,varianceFactor,a,Sv]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (Scales.a_pos q L n).ne')]
  have hDisp:Sd≤4*R*P+dn*Q:=by
    have hh:=displacement_sum (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) (c 0 k) (c 1 k)
    have hPident:=hPoint.2.2.1
    have hQident:=hPoint.2.2.2.1
    change positionDifference L k (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) (c 0 k) (c 1 k)=P at hPident
    change shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)=Q at hQident
    have hRP:R*P=‖(c 0 k-mean (fun i=>μ 0 n i t))-(c 1 k-mean (fun i=>μ 1 n i t))‖:=by
      rw [←hPident]
      dsimp only [positionDifference,R]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.R_pos L k).ne']
    have hdQ:dn*Q=∑i:Fin 4,‖(center (μ 0 n i t)-mean (fun i=>μ 0 n i t))-
        (center (μ 1 n i t)-mean (fun i=>μ 1 n i t))‖:=by
      rw [←hQident]
      dsimp only [shapeDifference,dn]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.d_pos q L n).ne']
    rw [←hRP,←hdQ] at hh
    exact hh.trans_eq (by ring)
  have hRnk:Scales.R L n≤R:=StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hnMem:n∈(Finset.range (n+1)).erase k:=
    Finset.mem_erase.mpr ⟨hkn.ne.symm,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hMassCoeff:Γ/R^2≤4*Scales.h L^Scales.beta q:=by
    have hh:=Finset.single_le_sum (s:=(Finset.range (n+1)).erase k)
      (f:=fun j=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)
      (fun j _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)) hnMem
    rw [max_eq_left hRnk] at hh
    exact hh.trans (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale hkn.le)
  have hTranslation:τ*Γ*dn/R^3≤Scales.positionRatio q L n^3:=by
    simpa only [one_mul,one_pow,div_one] using
      HierarchyRelativeCoefficientSums.nth_translation (q:=q) hL (by norm_num : (0:ℝ)<1) hkn
  have hVariance:τ*Γ*a^2/R^4≤Scales.eta q L n^2:=by
    simpa only [one_mul,one_pow,div_one] using
      HierarchyRelativeCoefficientSums.nth_variance hq hL (by norm_num : (0:ℝ)<1) hkn
  have hSumH:(∑l:Fin 4,Γ*((6/(R/2)^4)*‖(c 0 k-b 0 n l)-(c 1 k-b 1 n l)‖+
      (176/(R/2)^5)*(variance (μ 0 n l t)+variance (μ 1 n l t))))=
      Γ*((6/(R/2)^4)*Sd+(176/(R/2)^5)*Sv):=by
    rw [←Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    simp only [Sd,Sv,Finset.sum_add_distrib]
  have hScaled:(τ/R)*‖E 1-E 0‖≤
      128*(τ*Γ/R^2)*(d/R)^2*D+τ*Γ*((d/R)^2*J)*(24/R^3*Sd+1408/R^4*Sv):=by
    have hh:=hTaylor.2.2.2.2.2
    rw [norm_smul,Real.norm_of_nonneg (div_pos hτ hR).le] at hh
    change (τ/R)*‖E 1-E 0‖≤(τ/R)*(4*(2*Γ/(R/2)^3*d^2*2*D)+
      (∑l:Fin 4,Γ*((6/(R/2)^4)*‖(c 0 k-b 0 n l)-(c 1 k-b 1 n l)‖+
        (176/(R/2)^5)*(variance (μ 0 n l t)+variance (μ 1 n l t))))*d^2*J/4) at hh
    rw [hSumH] at hh
    apply hh.trans_eq
    field_simp [hR.ne']
    ring
  have hShape:128*(τ*Γ/R^2)*(d/R)^2*D≤8*τ*Scales.h L^Scales.beta q*D:=by
    have hh:=mul_le_mul_of_nonneg_left hrSq (by positivity : 0≤128*(τ*Γ/R^2)*D)
    have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMassCoeff hτ.le) (norm_nonneg (y 1 k-y 0 k))
    calc
      _≤2*(τ*Γ/R^2)*D:=by convert! hh using 1 <;> ring
      _≤8*τ*Scales.h L^Scales.beta q*D:=by convert! mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2) using 1 <;> ring
  have hField:τ*Γ*((d/R)^2*J)*(24/R^3*Sd+1408/R^4*Sv)≤
      96*τ*Scales.h L^Scales.beta q*P+6*Scales.positionRatio q L n^3*Q+352*Scales.eta q L n^2*V:=by
    have hPositive:0≤24/R^3*Sd+1408/R^4*Sv:=by positivity
    have hj:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrJ (mul_pos hτ hΓ).le) hPositive
    have hdsp:=mul_le_mul_of_nonneg_left hDisp (by positivity : 0≤6*(τ*Γ/R^3))
    have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMassCoeff hτ.le) hP
    have htq:=mul_le_mul_of_nonneg_right hTranslation hQ
    have hv:=mul_le_mul_of_nonneg_right hVariance hV
    calc
      _≤6*(τ*Γ/R^3)*Sd+352*(τ*Γ/R^4)*Sv:=by convert! hj using 1; ring
      _≤24*(τ*Γ/R^2)*P+6*(τ*Γ*dn/R^3)*Q+352*(τ*Γ*a^2/R^4)*V:=by
        rw [←haV]
        convert! add_le_add_right hdsp (352*(τ*Γ/R^4)*(a^2*V)) using 1 <;> (field_simp [hR.ne']; ring)
      _≤_:=by
        have hm':24*(τ*Γ/R^2)*P≤96*τ*Scales.h L^Scales.beta q*P:=by
          convert! mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤24) using 1 <;> ring
        have ht':6*(τ*Γ*dn/R^3)*Q≤6*Scales.positionRatio q L n^3*Q:=by
          convert! mul_le_mul_of_nonneg_left htq (by norm_num : (0:ℝ)≤6) using 1 <;> ring
        have hv':352*(τ*Γ*a^2/R^4)*V≤352*Scales.eta q L n^2*V:=by
          convert! mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤352) using 1 <;> ring
        exact add_le_add (add_le_add hm' ht') hv'
  have hCorrection:(τ/R)*‖E 1-E 0‖≤96*τ*Scales.h L^Scales.beta q*P+
      8*τ*Scales.h L^Scales.beta q*D+6*Scales.positionRatio q L n^3*Q+352*Scales.eta q L n^2*V:=by
    exact hScaled.trans ((add_le_add hShape hField).trans_eq (by ring))
  refine ⟨hPoint.1,fun h i=>⟨hVarI h i,hVar h i⟩,hY,hJ,hCorrection,?_⟩
  have hDecomp:A 0-A 1=(u 0 (c 0 k)-u 1 (c 1 k))+(E 0-E 1):=by
    dsimp only [E]
    rw [sub_sub_sub_comm,add_comm (u 0 (c 0 k)-u 1 (c 1 k)),sub_add_cancel]
  have hTriangle:‖A 0-A 1‖≤‖u 0 (c 0 k)-u 1 (c 1 k)‖+‖E 1-E 0‖:=by
    rw [hDecomp,norm_sub_rev (E 1)]
    exact norm_add_le _ _
  have hh:=mul_le_mul_of_nonneg_left hTriangle (div_pos hτ hR).le
  have hFinal:=add_le_add hPoint.2.2.2.2.2 hCorrection
  exact hh.trans (by convert! hFinal using 1 <;> ring)

end EulerLean.Patch.HierarchyNthSourceCentroidAverageC1
