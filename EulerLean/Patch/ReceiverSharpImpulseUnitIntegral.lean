import EulerLean.Patch.ReceiverFineSharpImpulse
import EulerLean.Patch.ReceiverMaterialSupremum
import EulerLean.Scales.ReceiverComparisonMargins

/-! Genuine unit-weight impulse integration from the sharp B_n row. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverSharpImpulseUnitIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth Scales CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedCommonProjectionsC1 SelectedFineUpperOffsetAffineHelper
open HierarchyQuietSelectedNeutralUpperC1 WeightedWienerSpace CircularMultiplier
open SourceNormalizationJetsC1 ActivatedLargerObserverTailBounds ReceiverImpulseWeightedIntegral
open ReceiverFineWeightedIntegral CurrentWeightedDifferenceIntegral
open scoped ENNReal Topology

private theorem actual_ac {q L te T S : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T) :
    AbsolutelyContinuousOnInterval (actualImpulse q L te n μ Φ) 0 S := by
  let D := fun t => actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t
  have hτ := tau_pos q L n
  have hT : 0 ≤ T := (add_nonneg hte (mul_nonneg hτ.le hS)).trans hEnd
  have hteEnd : te ≤ te+tau q L n*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix := (hClosed (Fin.last n)).2.1.mono
    (show uIcc te (te+tau q L n*S) ⊆ uIcc (0:ℝ) T by
      rw [uIcc_of_le hteEnd,uIcc_of_le hT]
      exact Icc_subset_Icc hte hEnd)
  have hShift : AbsolutelyContinuousOnInterval (fun t => D (te+t)) 0 (tau q L n*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero,D,Fin.val_last] using hPrefix
  have hMul := ACTimeScaling.precomp_positive_mul (f:=fun t=>D (te+t))
    (a:=0) (b:=S) hτ (by simpa only [mul_zero] using hShift)
  let P : FullChartSmooth.Parameters →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
  have hP := Flow.absolutelyContinuousOnInterval_continuousLinearMap hMul P
  exact hP.const_smul (positionRatio q L n)⁻¹

private theorem actual_jet {q L T te s : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (ht : time te (tau q L n) s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (actualImpulse q L te n μ Φ) (deriv (actualImpulse q L te n μ Φ) s) s := by
  have hj := ActualCoarseParameterDifferenceIntegral.observed_jet hJets (Fin.last n) ht
  have hx := HasDerivAt.const_smul ((positionRatio q L n)⁻¹) hj.snd.snd
  exact hx.differentiableAt.hasDerivAt

/-- Original AC and actual Euler/chart jets give genuine vector L1
BEFORE every closed-prefix impulse integral, retaining its real entry. -/
private theorem integral_data {q L T te S : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T) :
    let X := actualImpulse q L te n μ Φ
    AbsolutelyContinuousOnInterval X 0 S ∧ IntegrableOn (deriv X) (Icc 0 S) ∧
    (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) ∧
    ∀ s ∈ Icc (0:ℝ) S, X s=X 0+∫ z in 0..s,deriv X z ∧
      ‖X s‖ ≤ ‖X 0‖+∫ z in 0..s,‖deriv X z‖ := by
  dsimp only
  have hX := actual_ac hClosed hte hS hEnd
  have hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (actualImpulse q L te n μ Φ) (deriv (actualImpulse q L te n μ Φ) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply actual_jet hJets
    have hτ := tau_pos q L n
    exact ⟨lt_add_of_le_of_pos hte (mul_pos hτ hs.1),
      by
        dsimp only [time] at hEnd ⊢
        linarith only [hEnd,mul_lt_mul_of_pos_left hs.2 hτ]⟩
  have hI := FinitePlaneACIntegralEquation.plane_integrable hS hX hD
  have hEq := PlanarACIntegralEquation.eq_integral hS hX hI hD
  refine ⟨hX,hI,hD,?_⟩
  intro s hs
  refine ⟨hEq s hs,?_⟩
  calc
    _ ≤ ‖actualImpulse q L te n μ Φ 0‖+‖∫ z in 0..s,deriv (actualImpulse q L te n μ Φ) z‖ :=
      (hEq s hs).symm ▸ norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1)

private theorem at_budget {q L δ T t tinObs sObs κ Λ Cy Cevt Cc Cv H : ℝ} {n N : ℕ}
    (hEvt : 0 ≤ Cevt)
    (ht : t ∈ Icc (0:ℝ) T) (hAge : t/tau q L n ≤ H)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (Z : Fin 2 → Plane)
    (hUpper : FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)))
    (hVar : ∀ h : Fin 2,(∑ i : Fin 4,variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) :
    let A := tau q L n*h L^beta q
    let p := positionRatio q L n
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    let Ef := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2)
    let tail := tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1)
    ReceiverFineSharpImpulse.budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G ≤
      (32*A+tail)*‖xi‖+
      (1044480+552960*Cy)*(Cevt*p^2)*E+
      2048*Cc*(Cevt*p^2)*Ef+tail*(Cevt*p^2*H+64)+2048*Cv*p^2*(eta q L n)^2 := by
  dsimp only
  let τ := tau q L n
  let p := positionRatio q L n
  let age := t/τ
  let A := τ*h L^beta q
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let Ef := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs τ sObs)).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs τ sObs)).2.2)
  let M1 := fun h : Fin 2 => tailWeight q L t N n (μ h)
  let SI := fun h : Fin 2 => ∑ j∈Finset.Ico (n+1) (N+1),‖impulse q L (μ h) j t‖
  let M2 := fun h : Fin 2 => 8*M1 h-32*(τ/(R L n)^3)*SI h
  let tail := M1 0+M1 1
  have hτ0 : 0 ≤ τ := (tau_pos q L n).le
  have hR0 : 0 ≤ R L n := (R_pos L n).le
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hE : 0 ≤ E := by dsimp only [E,coordinateMaximum];positivity
  have hAge0 : 0 ≤ age := div_nonneg ht.1 (tau_pos q L n).le
  have hH0 : 0 ≤ H := hAge0.trans hAge
  have hM (h : Fin 2) : 0 ≤ M1 h := by
    have hCore := (hUpper.1 h).2.2.2.2.2.2.2.1
    exact (norm_nonneg _).trans ((hCore.2.2.2 0 (by simp)).2.2.1)
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 (h : Fin 2) : M2 h ≤ 8*M1 h := sub_le_self _ (by
    dsimp only [SI,τ];positivity)
  have hV : HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) ≤ 16*Cv := by
    unfold HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hBudget : ReceiverFineSharpImpulse.budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G =
      (32*A*‖xi‖+2048*Cc*(Cevt*p^2)*Ef+(1044480+552960*Cy)*(Cevt*p^2)*E)+
      (M1 1*‖xi‖+tail*(Cevt*p^2)*age+8*(M2 0+M2 1))+
      128*p^2*(eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) := by
    dsimp only [ReceiverFineSharpImpulse.budget,M1,M2,SI,tail,tailWeight,impulse,groupedCost,SourceRigidResidual.mean,A,E,Ef,xi,p,age,τ]
    ring
  rw [hBudget]
  have hMw := mul_le_mul_of_nonneg_left (add_le_add (hM2 0) (hM2 1)) (by norm_num : (0:ℝ)≤8)
  have hX := mul_le_mul_of_nonneg_right (show M1 1≤M1 0+M1 1 from le_add_of_nonneg_left (hM 0)) (norm_nonneg xi)
  have hVu := mul_le_mul_of_nonneg_left hV (by positivity : 0≤128*p^2*(eta q L n)^2)
  have hTage := mul_le_mul_of_nonneg_left hAge (by positivity : 0≤tail*Cevt*p^2)
  dsimp only [tail] at *
  nlinarith only [hMw,hX,hVu,hTage]


private theorem with_majorant {q L δ T t tinObs sObs κ Λ Cy Cevt Cc Cv H P : ℝ} {n N : ℕ}
    (hEvt : 0 ≤ Cevt)
    (ht : t ∈ Icc (0:ℝ) T) (hAge : t/tau q L n ≤ H)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (Z : Fin 2 → Plane)
    (hUpper : FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)))
    (hVar : ∀ h : Fin 2,(∑ i : Fin 4,variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hTail : tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ P) :
    let A := tau q L n*h L^beta q
    let p := positionRatio q L n
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    let Ef := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2)
    let tail := P
    ReceiverFineSharpImpulse.budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G ≤
      (32*A+tail)*‖xi‖+
      (1044480+552960*Cy)*(Cevt*p^2)*E+
      2048*Cc*(Cevt*p^2)*Ef+tail*(Cevt*p^2*H+64)+2048*Cv*p^2*(eta q L n)^2 := by
  dsimp only
  have hBudget := at_budget (tinObs:=tinObs) (sObs:=sObs) (κ:=κ) (Λ:=Λ) (Cy:=Cy) (Cc:=Cc) hEvt ht hAge μ Φ G Z hUpper hVar
  have hH : 0 ≤ H := (div_nonneg ht.1 (tau_pos q L n).le).trans hAge
  have hMul1 := mul_le_mul_of_nonneg_right hTail (by positivity : 0 ≤
    ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2)‖)
  have hMul2 := mul_le_mul_of_nonneg_right hTail (by positivity : 0 ≤ Cevt*(positionRatio q L n)^2*H+64)
  nlinarith only [hBudget,hMul1,hMul2]


def numericalPrice (q L te S κ Λ Cy Cevt Cc Cv:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ) (Pmax:ℝ) (s:ℝ):ℝ:=
  let A:=tau q L n*h L^beta q
  let p:=positionRatio q L n
  let B:=Cevt*p^2
  let H:=te/tau q L n+S
  let t:=time te (tau q L n) s
  (32*A+Pmax)*‖actualImpulse q L te n μ Φ s‖+
    (1044480+552960*Cy)*B*coordinateMaximum q L κ Λ μ n Φ G t+
    2048*Cc*B*‖actualDifference q L te n μ Φ s‖+
    Pmax*(B*H+64)+2048*Cv*p^2*(eta q L n)^2

private theorem on_prefix
    {q L δ rn T te S κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt Cc Cv Pmax:ℝ}
    {n N:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hUnit:T≤1) (hCy:0≤Cy) (hEvt:1≤Cevt)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hClosed:ClosedParameterData q L T n μ Φ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (hMean:HierarchyMatchedLowerMeanBallDerivativesC1.MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:HierarchyMatchedLowerCenteredFieldC1.CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hFine:FineConfigurationData Cc q L T n μ Φ)
    (hRows:ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)))
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hSharp:HierarchyQuietSelectedAlignedMeanC1.SelectedSharpFinePatchData q L rn T n N Ω μ)
    (hte:0≤te) (hS:0≤S) (hEnd:time te (tau q L n) S≤T)
    (hCoarse:ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T))
    (hClock:∀s∈Ioo (0:ℝ) S,∀j:Fin n,time te (tau q L n) s/tau q L j≤τStar)
    (hUpper:∀s∈Ioo (0:ℝ) S,∃Z:Fin 2→Plane,
      FineUpperOffsetData q L δ n (fun _=>N) μ (time te (tau q L n) s) Z (Φ (Fin.last n)))
    (hVar:∀s∈Ioo (0:ℝ) S,∀h:Fin 2,
      (∑i:Fin 4,variance (μ h n i (time te (tau q L n) s)))≤8*Cv*(a q L n)^2)
    (hTail:∀s∈Ioo (0:ℝ) S,
      tailWeight q L (time te (tau q L n) s) N n (μ 0)+
        tailWeight q L (time te (tau q L n) s) N n (μ 1)≤Pmax):
    let X:=actualImpulse q L te n μ Φ
    let P:=numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G Pmax
    AbsolutelyContinuousOnInterval X 0 S ∧ IntegrableOn (deriv X) (Icc 0 S) ∧
    (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) ∧
    (∀s∈Icc (0:ℝ) S,X s=X 0+∫z in 0..s,deriv X z ∧
      ‖X s‖≤‖X 0‖+∫z in 0..s,‖deriv X z‖) ∧
    ContinuousOn P (Icc 0 S) ∧ IntegrableOn P (Icc 0 S) ∧
    ∀s∈Ioo (0:ℝ) S,‖deriv X s‖≤P s:=by
  obtain ⟨hX,hI,hD,hInt⟩:=integral_data hClosed hJets hte hS hEnd
  have hPaths:=ReceiverMaterialSupremum.continuous_paths hte hEnd hClosed hCoarse
  have hPC:ContinuousOn (numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G Pmax) (Icc 0 S):=by
    have hXiC:=hX.continuousOn.mono Icc_subset_uIcc
    exact (((continuousOn_const.mul hXiC.norm).add (continuousOn_const.mul hPaths.2)).add
      (continuousOn_const.mul hPaths.1.norm)).add continuousOn_const |>.add continuousOn_const
  refine ⟨hX,hI,hD,hInt,hPC,hPC.integrableOn_Icc,?_⟩
  intro s hs
  let t:=time te (tau q L n) s
  have hτ:=tau_pos q L n
  have ht:t∈Ioo (0:ℝ) T:=by
    constructor
    · exact lt_add_of_le_of_pos hte (mul_pos hτ hs.1)
    · dsimp only [t,time] at hEnd ⊢
      linarith only [hEnd,mul_lt_mul_of_pos_left hs.2 hτ]
  have hEta (j:Fin n):eta q L j≤1:=
    (SourceEtaSmall.eta_le_etaStar hq (L_pos_of_log_eight_le hL).le j).trans
      (etaStar_le_one hq (L_pos_of_log_eight_le hL).le)
  have hPar (h:Fin 2):=(hRows t (Ioo_subset_Icc_self ht) h).2
  obtain ⟨Z,hU⟩:=hUpper s hs
  obtain ⟨_,_,_,_,_,_,_,_,v,hv,hvEq,hNorm,_⟩:=ReceiverFineSharpImpulse.at_query
    hq hL hUnit hEvt hCy Ω μ Φ G hJets hMean hCentered hActual hEta ht (hClock s hs)
    (fun h=>(hPar h).1) (fun h=>(hPar h).2.1) (fun h=>(hPar h).2.2)
    hFine hScaled Z hU hSharp (show time te (tau q L n) s=t from rfl)
  have hAge:t/tau q L n≤te/tau q L n+S:=by
    dsimp only [t,time]
    rw [add_div,mul_div_cancel_left₀ s hτ.ne']
    exact add_le_add le_rfl hs.2.le
  have hP:=with_majorant (tinObs:=te) (sObs:=s) (κ:=κ) (Λ:=Λ) (Cy:=Cy) (Cc:=Cc)
    (zero_le_one.trans hEvt) (Ioo_subset_Icc_self ht) hAge μ Φ G Z hU (hVar s hs) (hTail s hs)
  change deriv (actualImpulse q L te n μ Φ) s=v at hvEq
  rw [hvEq]
  exact hNorm.trans hP


def capPrice (q L te S Cy Cevt Cc Cv Pmax:ℝ) (n:ℕ)
    (v:ReceiverMaterialSupremum.Components):ℝ:=
  let A:=tau q L n*h L^beta q
  let p:=positionRatio q L n
  let B:=Cevt*p^2
  let H:=te/tau q L n+S
  (32*A+Pmax)*v.impulse+(1044480+552960*Cy)*B*v.coarse+
    2048*Cc*B*v.chart p+Pmax*(B*H+64)+2048*Cv*p^2*(eta q L n)^2

theorem supremum_rows
    {q L δ rn T te S κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt Cc Cv Pmax:ℝ}
    {n N:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hUnit:T≤1) (hCy:0≤Cy) (hEvt:1≤Cevt) (hCc:0≤Cc) (hCv:0≤Cv) (hPmax:0≤Pmax)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hClosed:ClosedParameterData q L T n μ Φ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (hMean:HierarchyMatchedLowerMeanBallDerivativesC1.MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:HierarchyMatchedLowerCenteredFieldC1.CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hFine:FineConfigurationData Cc q L T n μ Φ)
    (hRows:ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)))
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hSharp:HierarchyQuietSelectedAlignedMeanC1.SelectedSharpFinePatchData q L rn T n N Ω μ)
    (hte:0≤te) (hS:0≤S) (hEnd:time te (tau q L n) S≤T)
    (hCoarse:ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T))
    (hClock:∀s∈Ioo (0:ℝ) S,∀j:Fin n,time te (tau q L n) s/tau q L j≤τStar)
    (hUpper:∀s∈Ioo (0:ℝ) S,∃Z:Fin 2→Plane,
      FineUpperOffsetData q L δ n (fun _=>N) μ (time te (tau q L n) s) Z (Φ (Fin.last n)))
    (hVar:∀s∈Ioo (0:ℝ) S,∀h:Fin 2,
      (∑i:Fin 4,variance (μ h n i (time te (tau q L n) s)))≤8*Cv*(a q L n)^2)
    (hTail:∀s∈Ioo (0:ℝ) S,
      tailWeight q L (time te (tau q L n) s) N n (μ 0)+
        tailWeight q L (time te (tau q L n) s) N n (μ 1)≤Pmax):
    (let X:=actualImpulse q L te n μ Φ
    let P:=numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G Pmax
    AbsolutelyContinuousOnInterval X 0 S ∧ IntegrableOn (deriv X) (Icc 0 S) ∧
    (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt X (deriv X s) s) ∧
    (∀s∈Icc (0:ℝ) S,X s=X 0+∫z in 0..s,deriv X z ∧
      ‖X s‖≤‖X 0‖+∫z in 0..s,‖deriv X z‖) ∧
    ContinuousOn P (Icc 0 S) ∧ IntegrableOn P (Icc 0 S) ∧
    ∀s∈Ioo (0:ℝ) S,‖deriv X s‖≤P s) ∧
    let v:=ReceiverMaterialSupremum.components q L κ Λ te S n μ Φ G (fun _=>0)
    (v.impulse:ℝ)≤‖actualImpulse q L te n μ Φ 0‖+
      S*capPrice q L te S Cy Cevt Cc Cv Pmax n v
 :=by
  have hData:=on_prefix hq hL hUnit hCy hEvt Ω μ Φ G hClosed hJets hMean hCentered hActual
    hFine hRows hScaled hSharp hte hS hEnd hCoarse hClock hUpper hVar hTail
  refine ⟨hData,?_⟩
  let X:=actualImpulse q L te n μ Φ
  let v:=ReceiverMaterialSupremum.components q L κ Λ te S n μ Φ G (fun _=>0)
  let K:=capPrice q L te S Cy Cevt Cc Cv Pmax n v
  have hz:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S):=integrableOn_zero
  have hXiC:ContinuousOn X (Icc 0 S):=hData.1.continuousOn.mono Icc_subset_uIcc
  have hτ:0<tau q L n:=tau_pos q L n
  have hh:0<h L:=h_pos L
  have hEvt0:0≤Cevt:=zero_le_one.trans hEvt
  have hK:0≤K:=by dsimp only [K,capPrice];positivity
  have hCaps (z:ℝ)(hzS:z∈Icc (0:ℝ) S):
      ‖X z‖≤v.impulse ∧
      coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) z)≤v.coarse ∧
      ‖actualDifference q L te n μ Φ z‖≤(v.chart (positionRatio q L n):ℝ):=by
    have hh:=ReceiverMaterialSupremum.component_bounds (a:=fun _=>0) hte hS hEnd hClosed hCoarse hz z hzS
    simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] at hh
    refine ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,?_⟩
    simpa only [ReceiverMaterialSupremum.Components.chart,NNReal.coe_add,NNReal.coe_mul,
      Real.coe_toNNReal _ (positionRatio_pos q L n).le] using hh.2.2.2.2.2.2
  have hPK (z:ℝ)(hzS:z∈Icc (0:ℝ) S):
      numericalPrice q L te S κ Λ Cy Cevt Cc Cv n μ Φ G Pmax z≤K:=by
    obtain ⟨hx,he,hf⟩:=hCaps z hzS
    dsimp only [numericalPrice,K,capPrice]
    exact add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity)))
      (mul_le_mul_of_nonneg_left hf (by positivity))) le_rfl) le_rfl
  have hPrefix (z:ℝ)(hzS:z∈Icc (0:ℝ) S):‖X z‖≤‖X 0‖+S*K:=by
    have hSmall:Icc (0:ℝ) z⊆Icc (0:ℝ) S:=Icc_subset_Icc le_rfl hzS.2
    have hI0:IntegrableOn (fun r=>‖deriv X r‖) (Icc 0 S):=hData.2.1.norm
    have hNI:IntervalIntegrable (fun r=>‖deriv X r‖) volume 0 z:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hzS.1).mpr (hI0.mono_set hSmall)
    have hAE:∀ᵐr∂((volume:Measure ℝ).restrict (Icc 0 z)),‖deriv X r‖≤K:=by
      rw [←Measure.restrict_congr_set (μ:=volume) (s:=Ioo 0 z) (t:=Icc 0 z) Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hrS:r∈Ioo (0:ℝ) S:=⟨hr.1,hr.2.trans_le hzS.2⟩
      exact (hData.2.2.2.2.2.2 r hrS).trans (hPK r (Ioo_subset_Icc_self hrS))
    have hBound:=intervalIntegral.integral_mono_ae_restrict hzS.1 hNI (intervalIntegrable_const (c:=K)) hAE
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hBound
    have hFTC:= (hData.2.2.2.1 z hzS).2
    exact hFTC.trans (add_le_add le_rfl (hBound.trans (mul_le_mul_of_nonneg_right hzS.2 hK)))
  change (ReceiverMaterialSupremum.weightedNorm (fun _=>0) S X:ℝ)≤_
  apply (ReceiverMaterialSupremum.norm_le_iff hS hz hXiC).mpr
  intro z hzS
  simpa only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] using hPrefix z hzS


/-- Every fixed scheduled polynomial pays all scalar bases in the sharp row,
at one hierarchy threshold before every finite cutoff. -/
theorem eventually_unit_cost {q tol:ℝ} (hq:3≤q) (htol:0<tol) (m:ℕ):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,
      (1+ell q L n)^m*(tau q L n*h L^beta q+(positionRatio q L n)^2+
        (eta q L n)^2+epsilon q L n)≤tol:=by
  obtain ⟨C,hC,hH⟩:=ReceiverComparisonMargins.horizon hq
  filter_upwards [hH,ReceiverComparisonMargins.comparison hq (half_pos htol) m,
    EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one (by norm_num)
      (pow_nonneg hC.le m) (half_pos htol) m 0,eventually_ge_atTop (Real.log 8)]
    with L hH hMain hPay hL
  intro n
  let P:ℝ:=(1+ell q L n)^m
  let X:=Real.log (D q L n)
  let b:=epsilon q L n+ReferenceBox.width q L n+(D q L n)⁻¹
  have hL0:=L_pos_of_log_eight_le hL
  have hp:0≤P:=pow_nonneg (by linarith only [ell_nonneg hq hL n]) m
  have hε:0≤epsilon q L n:=(epsilon_pos hL0 q n).le
  have hWidth:0≤ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hInv:0≤(D q L n)⁻¹:=(inv_pos.mpr (D_pos hL0 q n)).le
  have hBase:epsilon q L n≤b:=by dsimp only [b];linarith only [hWidth,hInv]
  have hb:0≤b:=hε.trans hBase
  have hPoly:P≤C^m*(1+X)^m:=by
    simpa only [mul_pow] using pow_le_pow_left₀
      (show 0≤1+ell q L n from by linarith only [ell_nonneg hq hL n]) (hH n) m
  have hSmall: P*(tau q L n*h L^beta q+(positionRatio q L n)^2+(eta q L n)^2)≤tol/2:=by
    have hVar:0≤(eta q L n)^2/epsilon q L n:=div_nonneg (sq_nonneg _) hε
    have hCmp:=hMain n
    dsimp only [ReferenceBox.width] at hCmp
    have hh:=mul_nonneg hp hVar
    change P*(_+_+_)≤tol/2 at hCmp
    nlinarith only [hCmp,hh]
  have hPaid: C^m*(1+X)^m*b≤tol/2:=by
    have hh:=(hPay n).2.1.trans (hPay n).2.2
    simpa only [one_mul,zero_mul,Real.exp_zero,mul_one] using hh
  have hEps: P*epsilon q L n≤tol/2:=
    (mul_le_mul_of_nonneg_left hBase hp).trans ((mul_le_mul_of_nonneg_right hPoly hb).trans hPaid)
  change P*(_+_+_+_)≤tol
  nlinarith only [hSmall,hEps]

/-- Pure numerical absorption of the actual impulse component row.
The two margins are explicit; no physical supplier is claimed here. -/
theorem unit_of_margins {X entry S a b:ℝ} (hX:0≤X)
    (hRow:X≤entry+S*(a*X+b)) (hSelf:S*a≤1/2) (hSource:entry+S*b≤1/4):
    X≤1/2:=by
  have hh:=mul_le_mul_of_nonneg_right hSelf hX
  nlinarith only [hRow,hSource,hh]

end EulerLean.Patch.ReceiverSharpImpulseUnitIntegral
