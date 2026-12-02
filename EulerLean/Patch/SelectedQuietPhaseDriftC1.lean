import EulerLean.Patch.HierarchyQuietSelectedStableRateC1
import EulerLean.Patch.HierarchySourceActionIntegralC1
import EulerLean.Vortex.SourcePhaseRateDifference

/-! Actual quiet lift drift, printed55.
The original selected quiet data and SAME given physical-zero lift are used.
No triggered upper envelope, new family/phase choice or weighted growth is claimed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedQuietPhaseDriftHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField CanonicalSpatialRescaling
open TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedStableRateC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

def phaseCoefficient : ℝ := Classical.choose SourcePhaseRateDifference.exists_bound

private theorem phase_baseline {p:ℝ×ℝ×ℝ} (hp:p∈smallSaddleBox):
    |coordinatePhaseRate p+1|≤phaseCoefficient*(|p.1-1|+|p.2.1|+|p.2.2|):=by
  have hbase:(1,0,0)∈smallSaddleBox:=by norm_num [smallSaddleBox]
  have hg:coordinatePhaseRate (1,0,0)=-1:=by
    norm_num [coordinatePhaseRate,shapePhaseRate,inverseSaddleShape,inverseRadius,
      inverseRadiusRatio,inverseAngle]
  have hc:0≤phaseCoefficient:=le_trans zero_le_one (Classical.choose_spec SourcePhaseRateDifference.exists_bound).1
  have hb:|SourcePhaseRateDifference.coefficientA p (1,0,0)|+
      |SourcePhaseRateDifference.coefficientU p (1,0,0)|+
      |SourcePhaseRateDifference.coefficientV p (1,0,0)|≤phaseCoefficient:=
    ((Classical.choose_spec SourcePhaseRateDifference.exists_bound).2 p hp (1,0,0) hbase).2
  have ha:|SourcePhaseRateDifference.coefficientA p (1,0,0)|≤phaseCoefficient:=by
    linarith only [hb,abs_nonneg (SourcePhaseRateDifference.coefficientU p (1,0,0)),
      abs_nonneg (SourcePhaseRateDifference.coefficientV p (1,0,0))]
  have hu:|SourcePhaseRateDifference.coefficientU p (1,0,0)|≤phaseCoefficient:=by
    linarith only [hb,abs_nonneg (SourcePhaseRateDifference.coefficientA p (1,0,0)),
      abs_nonneg (SourcePhaseRateDifference.coefficientV p (1,0,0))]
  have hv:|SourcePhaseRateDifference.coefficientV p (1,0,0)|≤phaseCoefficient:=by
    linarith only [hb,abs_nonneg (SourcePhaseRateDifference.coefficientA p (1,0,0)),
      abs_nonneg (SourcePhaseRateDifference.coefficientU p (1,0,0))]
  have he:=SourcePhaseRateDifference.column_difference hp hbase
  rw [hg] at he
  simp only [sub_neg_eq_add,sub_zero] at he
  rw [he]
  calc
    _≤|SourcePhaseRateDifference.coefficientA p (1,0,0)*(p.1-1)|+
        |SourcePhaseRateDifference.coefficientU p (1,0,0)*p.2.1|+
        |SourcePhaseRateDifference.coefficientV p (1,0,0)*p.2.2|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _≤phaseCoefficient*|p.1-1|+phaseCoefficient*|p.2.1|+phaseCoefficient*|p.2.2|:=by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hu (abs_nonneg _))) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    _=_:=by ring

def driftConstant (B Cvar Cphase Cevt:ℝ):ℝ:=
  1+|phaseCoefficient| *(|HierarchySourceActionIntegralC1.actionConstant Cvar|+|B|+
    |HierarchySourceStableBoundC1.stableConstant Cvar|)+
    |Cphase| *(|Cevt|+1+33792*|Cvar|)

theorem quiet_drift {q L B δ r C ε η Cphase Cres Cevt Cb T:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<r) (hrmax:r≤1/16)
    (hC:1≤C) (hCphase:0≤Cphase) (hT:0<T) (hT1:T≤1)
    (degrees:Finset ℕ) (hNumeric:QuietNumericalData q L B ε δ r η (2*C) degrees)
    {N:ℕ} {hq0:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} (hQuiet:QuietData q L B δ r C N eQ pquiet)
    (hBudget:QuietPatchBudgetData q L δ r (2*C) N (eQ pquiet).vorticity
      (QuietHierarchyInitialCarrier.tag eQ pquiet))
    (hStable:QuietStableData q L (2*C) Cb N (QuietHierarchyInitialCarrier.tag eQ pquiet))
    (hGrowth:QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet))
    (n:Fin (N+1)) (Φ:ℝ→ℝ)
    (hWitness:PhaseWitnessData q L δ 0 (T/Scales.tau q L n) Cphase Cres n N
      (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) Φ):
    let τ:=Scales.tau q L n
    let S:=T/τ
    let w:=Scales.ReferenceBox.width q L n
    let D:=driftConstant B (2*C) Cphase Cevt
    let Θ:=fun s=>Φ (time 0 τ s)
    0<D ∧ Integrable (fun s:ℝ=>|deriv (fun v=>Θ v+v) s|)
      ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀s∈Ioo (0:ℝ) S,|deriv Θ s+1|≤D*w*(1+s)) ∧
      ∀s∈Icc (0:ℝ) S,|Θ s+s|≤D*w*(s+s^2):=by
  classical
  dsimp only
  let μ:=QuietHierarchyInitialCarrier.tag eQ pquiet
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet
  let Ω:=(eQ pquiet).vorticity
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let Sf:=1/τ
  let Cvar:=2*C
  let CA:=HierarchySourceActionIntegralC1.actionConstant Cvar
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  let w:=Scales.ReferenceBox.width q L n
  let D:=driftConstant B Cvar Cphase Cevt
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let γ:=fun s=>CenteredChart.axesCLM (fun i=>centers ν i s)
  let Θ:=fun s=>Φ (time 0 τ s)
  have hn:(n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hw:0≤w:=add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _)
  have hCvar:0≤Cvar:=by dsimp only [Cvar];linarith only [hC]
  have hD:0<D:=by dsimp only [D,driftConstant];positivity
  have hL:=hNumeric.1
  have hScale:=hNumeric.2.1
  have hTag:=hQuiet.2.1
  have hPrefix:=hQuiet.2.2.2.2.2.2.2.2.1
  have hData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hInit,htr,hTags,_⟩:=QuietHierarchyFiniteTagDataC1.properties hTag hPrefix pquiet
  have hInitAE:QuietHierarchyEulerParameterFamily.initial q L B pquiet=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ0:=Eventually.of_forall fun x=>congrFun hInit x
  let Z:=TransportedCanonicalReference.reference 1 Ω
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm (QuietHierarchyEulerParameterFamily.initial q L B pquiet) 1 volume).toReal+
      (eLpNorm (QuietHierarchyEulerParameterFamily.initial q L B pquiet) (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) Sf):time 0 τ s∈Icc (0:ℝ) 1:=by
    constructor
    · simpa only [time,zero_add] using mul_nonneg hτ.le hs.1
    · simpa only [time,zero_add,mul_comm] using (le_div_iff₀ hτ).mp hs.2
  have hAt (t:ℝ) (ht:t∈Icc (0:ℝ) 1):time 0 τ (t/τ)=t:=by
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hQ (t:ℝ) (ht:t∈Icc (0:ℝ) 1):=hBudget n 0 (t/τ) (by rwa [hAt t ht])
  have hMacro (t:ℝ) (ht:t∈Icc (0:ℝ) 1):∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0:=by
    have he:time 0 (Scales.tau q L n) (t/τ)=t:=hAt t ht
    simpa only [he] using (hQ t ht).2.1
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) 1):∀i,centers (μ n) i t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have he:time 0 (Scales.tau q L n) (t/τ)=t:=hAt t ht
    simpa only [he] using (hQ t ht).2.2.1
  have hBox (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ n i t)))∈SourceQuietChartClosure.sourceBox:=
    interior_subset (hData t ht n).1
  have hCoord (s:ℝ) (hs:s∈Icc (0:ℝ) Sf):
      ∃A U V θ:ℝ,∃ξ:Plane,|A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖ξ‖≤1/16 ∧
      γ s=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
    have hh:=SourceQuietChartPaths.coordinates (hBox _ (hTime s hs))
    obtain ⟨θ,hθ⟩:=hh.2.2.2.2.2.2
    exact ⟨_,_,_,θ,_,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hθ⟩
  have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) 1):∀i,
      ‖centers (μ n) i t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*d:=by
    obtain ⟨p,hp,hξ,hRec⟩:=hBox t ht
    have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
    have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.1.1],hp.2.1.2⟩
    have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hp.2.2.1],hp.2.2.2⟩
    exact (SourceChartPhysicalRadiusC1.bound_at hd (μ n · t)
      (fun i=>(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n i) (hTags n hn i).2.1 t ht).1)
      (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hMacro t ht n hn)
      hA hU hV hξ hRec).2
  have hVariance (t:ℝ) (ht:t∈Icc (0:ℝ) 1):(∑i,variance (μ n i t))≤4*Cvar*(Scales.a q L n)^2:=by
    have hh:=(hData t ht n).2.2.2.le
    simpa only [Cvar,show 4*(2*C)=8*C by ring] using hh
  have hSupp (s:ℝ) (hs:s∈Icc (0:ℝ) Sf):∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers ν i s) r→ν i s x=0:=
    (hBudget n 0 s (hTime s hs)).2.2.2.1
  have hDisk (i:Fin 4):μ0 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+d • CenteredGeometry.configuration 1 (pquiet.val n) 0 0 0 i):=by
    apply Eventually.of_forall
    intro x
    change QuietHierarchyInitialCarrier.initialTag q L B pquiet n i x=_
    simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn,QuietHierarchyEulerParameterFamily.centers]
    rfl
  have hAction:=HierarchySourceActionIntegralC1.bound zero_lt_one le_rfl hq hL hScale hδ hδmax hCvar hr hrmax
    hn (hNumeric.2.2.2.2.1 n) hflow hΩtr hΩ1 hΩTop μ μ0 (fun k _ i=>htr k i) hInitAE
    (fun k hk i=>(hTags k hk i).1) (fun k hk i=>(hTags k hk i).2.1)
    (fun k hk i=>(hTags k hk i).2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.1)
    (fun k hk i=>(hTags k hk i).2.2.2.2.1) (fun k hk i=>(hTags k hk i).2.2.2.2.2)
    Z hRef.1.continuous.continuousOn hMacro hCenters hRadius hVariance
    (Scales.R L n:Plane) (pquiet.val n) 0 0 hDisk hSupp hCoord
  have hAeq (s:ℝ) (hs:s∈Icc (0:ℝ) Sf):Intrinsic.A (γ s).1.1 (γ s).1.2=
      SourceActionRotationC0.action d (μ n) (time 0 τ s):=by
    have hMom:=(hBudget n 0 s (hTime s hs)).1
    have hhalf (a b:Plane):(d⁻¹ •a-d⁻¹ •b)/(2:Plane)=(2*d)⁻¹ •(a-b):=by
      simp only [Complex.real_smul,div_eq_mul_inv]
      push_cast
      simp only [mul_inv_rev]
      ring
    change Intrinsic.A ((centers ν 0 s-centers ν 1 s)/(2:Plane))
      ((centers ν 2 s-centers ν 3 s)/(2:Plane))=_
    simp_rw [show ∀i,centers ν i s=d⁻¹ •centers (μ n) i (time 0 τ s) from fun i=>(hMom i).2.2.1]
    exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
  have hThetaAC:AbsolutelyContinuousOnInterval Θ 0 S:=by
    simpa only [zero_div,neg_zero] using hWitness.2.2.2.2.2.2.2.2.2.2.1
  have hPhi0:Φ 0=0:=hWitness.2.2.2.2.2.2.1
  have hF0:(Θ 0+0)=0:=by simp only [Θ,time,mul_zero,zero_add,hPhi0]
  have hFAC:AbsolutelyContinuousOnInterval (fun s=>Θ s+s) 0 S:=
    hThetaAC.add (contDiff_id.contDiffOn.absolutelyContinuousOnInterval)
  have hFI:Integrable (fun s:ℝ=>|deriv (fun v=>Θ v+v) s|)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=by
    change IntegrableOn (fun s:ℝ=>|deriv (fun v=>Θ v+v) s|) (Icc 0 S) volume
    simpa only [Real.norm_eq_abs] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hFAC.intervalIntegrable_deriv.norm
  have hRate (s:ℝ) (hs:s∈Ioo (0:ℝ) S):|deriv Θ s+1|≤D*w*(1+s):=by
    have hsF:s∈Icc (0:ℝ) Sf:=⟨hs.1.le,hs.2.le.trans (div_le_div_of_nonneg_right hT1 hτ.le)⟩
    have ht:=hTime s hsF
    have hQ:=hBudget n 0 s ht
    have hFirst:=hQ.1
    have hResidual:=hWitness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hRes:=hResidual s (by simpa only [zero_div,neg_zero] using hs) (Z (time 0 τ s))
      hQ.2.1 hQ.2.2.1 r (1/2) hr (by norm_num) (by norm_num at hrmax ⊢;exact hrmax)
      (hNumeric.2.2.2.2.1 n) hQ.2.2.2.1 hQ.2.2.2.2.1
    have hE:=hQ.2.2.2.2.2.2.2.2.2.2.2
    let p:ℝ×ℝ×ℝ:=(Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
      ActualSaddle.V (γ s).1.1 (γ s).1.2)
    have hBoxN:γ s∈SourceQuietChartClosure.sourceBox:=hBox _ ht
    have hCoordinates:=SourceQuietChartPaths.coordinates hBoxN
    have hp:p∈smallSaddleBox:=by
      dsimp only [p]
      rw [←hCoordinates.1,←hCoordinates.2.1]
      refine ⟨?_,?_,?_⟩ <;> constructor <;>
        linarith only [(abs_le.mp hCoordinates.2.2.1).1,(abs_le.mp hCoordinates.2.2.1).2,
          (abs_le.mp hCoordinates.2.2.2.1).1,(abs_le.mp hCoordinates.2.2.2.1).2,
          (abs_le.mp hCoordinates.2.2.2.2.1).1,(abs_le.mp hCoordinates.2.2.2.2.1).2]
    have hActionNow:=((hAction.2.2.2.2 _ ht).2)
    have hAb:|p.1-1|≤|CA| *w*s:=by
      change |Intrinsic.A (γ s).1.1 (γ s).1.2-1|≤_
      rw [hAeq s hsF]
      calc
        _≤CA*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(time 0 τ s):=hActionNow
        _=CA*w*s:=by
          dsimp only [w,Scales.ReferenceBox.width,time]
          field_simp [hτ.ne']
          ring
        _≤_:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self CA) hw) hs.1.le
    have hUb:|p.2.1|≤|B| *w:=by
      have hm:normalizedCenters eQ pquiet (time 0 τ s) n=(fun i=>centers ν i s):=by
        funext i
        symm
        change center (ν i s)=_
        rw [(hFirst i).2.2.1]
        simp only [normalizedCenters,QuietHierarchyInitialCarrier.tag,dif_pos hn,radii,
          CorrectedEnergyStatic.center]
        rfl
      have hh:=hQuiet.2.2.2.2.2.2.2.2.2.1 _ ht n
      change |ContinuousUnstableObservable.value (CenteredChart.axesCLM (normalizedCenters eQ pquiet (time 0 τ s) n)).1|≤_ at hh
      rw [hm] at hh
      change |ActualSaddle.U (γ s).1.1 (γ s).1.2|≤_
      rw [←hCoordinates.1]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
    have hVb:|p.2.2|≤|CV| *w:=
      (hStable n hn _ ht).1.trans (mul_le_mul_of_nonneg_right (le_abs_self CV) hw)
    have hOff:=hGrowth n _ ht
    have hXi:‖(γ s).2‖^2≤|Cevt| *w*s:=by
      have hτtime:time 0 τ s/τ=s:=by simp only [time,zero_add,mul_div_cancel_left₀ _ hτ.ne']
      have hG:=hOff.2
      change ‖(γ s).2‖≤Scales.positionRatio q L n*(Cevt*(Scales.positionRatio q L n)^2)*(time 0 τ s/τ) ∧
        0≤Cevt*(Scales.positionRatio q L n)^2 ∧
        Cevt*(Scales.positionRatio q L n)^2≤Cevt*(τ*Scales.h L^Scales.beta q) ∧
        (Scales.positionRatio q L n)^2*(Cevt*(Scales.positionRatio q L n)^2)*(time 0 τ s/τ)≤1 at hG
      rw [hτtime] at hG
      have hP:=Scales.positionRatio_pos q L n
      have hSq:‖(γ s).2‖^2≤(Scales.positionRatio q L n*(Cevt*(Scales.positionRatio q L n)^2)*s)^2:=
        pow_le_pow_left₀ (norm_nonneg _) hG.1 2
      have hSmall:=hG.2.2.2
      have hB:=hG.2.1
      have hBA:=hG.2.2.1
      have hPay:(Scales.positionRatio q L n*(Cevt*(Scales.positionRatio q L n)^2)*s)^2≤
          Cevt*(τ*Scales.h L^Scales.beta q)*s:=by
        calc
          _=((Scales.positionRatio q L n)^2*(Cevt*(Scales.positionRatio q L n)^2)*s)*
              ((Cevt*(Scales.positionRatio q L n)^2)*s):=by ring
          _≤1*((Cevt*(Scales.positionRatio q L n)^2)*s):=
            mul_le_mul_of_nonneg_right hSmall (mul_nonneg hB hs.1.le)
          _≤_:=by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hBA hs.1.le
      exact (hSq.trans hPay).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_abs_self Cevt) (le_add_of_nonneg_right (sq_nonneg _))
          (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (abs_nonneg _)) hs.1.le)
    have hRaw:|deriv Θ s-coordinatePhaseRate p|≤Cphase*(‖(γ s).2‖^2+τ*Scales.h L^Scales.beta q+
        33792*Cvar*(Scales.eta q L n)^2):=
      hRes.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) hCphase)
    have hgb:=phase_baseline hp
    have hStep:|deriv Θ s+1|≤phaseCoefficient*(|CA| *w*s+|B| *w+|CV| *w)+
        Cphase*(|Cevt| *w*s+w+33792*|Cvar| *w):=by
      have hTriangle:|deriv Θ s+1|≤|deriv Θ s-coordinatePhaseRate p|+|coordinatePhaseRate p+1|:=by
        calc
          _=|(deriv Θ s-coordinatePhaseRate p)+(coordinatePhaseRate p+1)|:=congrArg abs (by ring)
          _≤_:=abs_add_le _ _
      apply hTriangle.trans
      apply (add_le_add hRaw hgb).trans
      have hTerm:=add_le_add (add_le_add hAb hUb) hVb
      have hCoeff0:0≤phaseCoefficient:=le_trans zero_le_one (Classical.choose_spec SourcePhaseRateDifference.exists_bound).1
      have hSmallW:τ*Scales.h L^Scales.beta q≤w:=le_add_of_nonneg_right (sq_nonneg _)
      have hEta:(Scales.eta q L n)^2≤w:=le_add_of_nonneg_left (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      have hCost:33792*Cvar*(Scales.eta q L n)^2≤33792*|Cvar| *w:=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self Cvar) (by norm_num)) hEta (sq_nonneg _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hTerm hCoeff0,
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hXi hSmallW) hCost) hCphase]
    have hs0:0≤s:=hs.1.le
    have hi:|CA| *w*s+|B| *w+|CV| *w≤(|CA|+|B|+|CV|)*w*(1+s):=by
      nlinarith only [mul_nonneg (abs_nonneg CA) hw,
        mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg B) (abs_nonneg CV)) hw) hs.1.le]
    have hj:|Cevt| *w*s+w+33792*|Cvar| *w≤(|Cevt|+1+33792*|Cvar|)*w*(1+s):=by
      nlinarith only [mul_nonneg (abs_nonneg Cevt) hw,
        mul_nonneg (mul_nonneg (by positivity:0≤1+33792*|Cvar|) hw) hs.1.le]
    calc
      _≤phaseCoefficient*(|CA| *w*s+|B| *w+|CV| *w)+
          Cphase*(|Cevt| *w*s+w+33792*|Cvar| *w):=hStep
      _≤|phaseCoefficient| *((|CA|+|B|+|CV|)*w*(1+s))+
          |Cphase| *((|Cevt|+1+33792*|Cvar|)*w*(1+s)):=
        add_le_add (mul_le_mul (le_abs_self phaseCoefficient) hi (by positivity) (abs_nonneg _))
          (mul_le_mul (le_abs_self Cphase) hj (by positivity) (abs_nonneg _))
      _=(D-1)*w*(1+s):=by dsimp only [D,driftConstant,CA,CV];ring
      _≤D*w*(1+s):=by nlinarith only [mul_nonneg hw (add_nonneg zero_le_one hs.1.le)]
  refine ⟨hD,hFI,hRate,?_⟩
  intro s hs
  have hsub:uIcc (0:ℝ) s⊆uIcc (0:ℝ) S:=by
    simpa only [uIcc_of_le hs.1,uIcc_of_le hS] using Icc_subset_Icc le_rfl hs.2
  have hFTC:Θ s+s=∫u in 0..s,deriv (fun v=>Θ v+v) u:=by
    rw [(hFAC.mono hsub).integral_deriv_eq_sub,hF0,sub_zero]
  have hNativeC1:ContDiffOn ℝ 1 Θ (Ioo (0:ℝ) S):=by
    simpa only [zero_div,neg_zero] using hWitness.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDer (u:ℝ) (hu:u∈Ioo (0:ℝ) S):HasDerivAt Θ (deriv Θ u) u:=
    (hNativeC1.contDiffAt (Ioo_mem_nhds hu.1 hu.2)).differentiableAt_one.hasDerivAt
  have hdom:∀ᵐu∂((volume:Measure ℝ).restrict (Icc 0 s)),
      |deriv (fun v=>Θ v+v) u|≤D*w*(1+u):=by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have huS:u∈Ioo (0:ℝ) S:=⟨hu.1,hu.2.trans_le hs.2⟩
    have he:deriv (fun v=>Θ v+v) u=deriv Θ u+1:=((hDer u huS).add (hasDerivAt_id u)).deriv
    rw [he]
    exact hRate u huS
  calc
    _=|∫u in 0..s,deriv (fun v=>Θ v+v) u|:=congrArg abs hFTC
    _≤∫u in 0..s,|deriv (fun v=>Θ v+v) u|:=by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f:=fun u:ℝ=>deriv (fun v=>Θ v+v) u) (μ:=volume) hs.1
    _≤∫u in 0..s,D*w*(1+u):=intervalIntegral.integral_mono_ae_restrict hs.1
      (by simpa only [Real.norm_eq_abs] using (hFAC.mono hsub).intervalIntegrable_deriv.norm)
      ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable _ _) hdom
    _=D*w*(s+s^2/2):=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add]
      · simp
      · exact intervalIntegrable_const
      · exact continuous_id.intervalIntegrable _ _
    _≤_:=mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg s]) (mul_nonneg hD.le hw)

end EulerLean.Patch.SelectedQuietPhaseDriftHelper
