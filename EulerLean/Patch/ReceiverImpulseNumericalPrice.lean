import EulerLean.Patch.ActualCoarsePatchFeedback
import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1
import EulerLean.Patch.PresectionReceiverTail

/-! Genuine numerical payment of the actual impulse query price. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverImpulseNumericalPrice
open Set MeasureTheory Euler Vortex ConfigurationField FullChartSmooth Scales CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCoarseSlopeC1
open SelectedFineUpperOffsetAffineHelper ActivatedLargerObserverTailBounds
open HierarchyQuietSelectedNeutralUpperC1 WeightedWienerSpace CircularMultiplier
open SourceNormalizationJetsC1 MatchedOutgoingNeutralEnvelopes ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem at_budget {q L δ T t tinObs sObs κ Λ Cy Cevt Cc Cv w H : ℝ} {n N : ℕ}
    (hCy : 0 ≤ Cy) (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hAge : t/tau q L n ≤ H)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hFine : FineConfigurationData Cc q L T n μ Φ) (Z : Fin 2 → Plane)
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
    w*ReceiverActualImpulseRow.budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G ≤
      (32*A+tail)*(w*‖xi‖)+
      (135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A)*(w*E)+
      2048*Cc*A*(w*Ef)+tail*(Cevt*p^2*H+64)+2048*Cv*p^2*(eta q L n)^2 := by
  dsimp only
  let τ := tau q L n
  let p := positionRatio q L n
  let age := t/τ
  let A := τ*h L^beta q
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Ef := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs τ sObs)).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs τ sObs)).2.2)
  let M1 := fun h : Fin 2 => tailWeight q L t N n (μ h)
  let SI := fun h : Fin 2 => ∑ j∈Finset.Ico (n+1) (N+1),‖impulse q L (μ h) j t‖
  let M2 := fun h : Fin 2 => 8*M1 h-32*(τ/(R L n)^3)*SI h
  let tail := M1 0+M1 1
  have hw0 : 0 ≤ w := hw.1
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
  obtain ⟨_,_,_,_,_,_,hQ⟩ := hFine t ht
  change Q ≤ 4*Cc*Ef at hQ
  have hV : HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) ≤ 16*Cv := by
    unfold HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hBudget : ReceiverActualImpulseRow.budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G =
      (32*A*‖xi‖+135168*A*(5+4*Cy)*E*(Cevt*p^2)*age+512*A*Q+(368640+12288*Cy)*A*E)+
      (M1 1*‖xi‖+tail*(Cevt*p^2)*age+8*(M2 0+M2 1))+
      128*p^2*(eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t) := by
    dsimp only [ReceiverActualImpulseRow.budget,M1,M2,SI,tail,tailWeight,impulse,groupedCost,SourceRigidResidual.mean,A,E,Q,Ef,xi,p,age,τ]
    ring
  rw [hBudget]
  have hQw := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ w*512*A)
  have hMw := mul_le_mul_of_nonneg_left (add_le_add (hM2 0) (hM2 1)) (by positivity : 0 ≤ w*8)
  have hX := mul_le_mul_of_nonneg_left (show M1 1 ≤ M1 0+M1 1 from le_add_of_nonneg_left (hM 0)) (by positivity : 0 ≤ w*‖xi‖)
  have hPw := mul_le_mul_of_nonneg_left hAge (by positivity : 0 ≤ w*135168*A*(5+4*Cy)*E*Cevt*p^2)
  have hVu := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ w*128*p^2*(eta q L n)^2)
  have hVw := mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ 2048*Cv*p^2*(eta q L n)^2)
  have hTw := mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ 64*tail)
  have hTage := mul_le_mul_of_nonneg_left hAge (by positivity : 0 ≤ w*tail*Cevt*p^2)
  have hHw := mul_le_mul_of_nonneg_left hw.2 (by
    positivity : 0 ≤ (M1 0+M1 1)*Cevt*p^2*H)
  dsimp only [tail] at *
  nlinarith only [hQw,hMw,hX,hPw,hVu,hVw,hTw,hTage,hHw]

/-- Payment with ANY verified majorant of the two actual physical tails,
including a compact adjacent donor on the preliminary interval. -/
theorem with_majorant {q L δ T t tinObs sObs κ Λ Cy Cevt Cc Cv w H P : ℝ} {n N : ℕ}
    (hCy : 0 ≤ Cy) (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hAge : t/tau q L n ≤ H)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hFine : FineConfigurationData Cc q L T n μ Φ) (Z : Fin 2 → Plane)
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
    w*ReceiverActualImpulseRow.budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G ≤
      (32*A+tail)*(w*‖xi‖)+
      (135168*A*(5+4*Cy)*Cevt*p^2*H+(368640+12288*Cy)*A)*(w*E)+
      2048*Cc*A*(w*Ef)+tail*(Cevt*p^2*H+64)+2048*Cv*p^2*(eta q L n)^2 := by
  dsimp only
  have hBudget := at_budget (tinObs:=tinObs) (sObs:=sObs) (κ:=κ) (Λ:=Λ) hCy hEvt hCv hw ht hAge μ Φ G hFine Z hUpper hVar
  have hw0 : 0 ≤ w := hw.1
  have hH : 0 ≤ H := (div_nonneg ht.1 (tau_pos q L n).le).trans hAge
  have hMul1 := mul_le_mul_of_nonneg_right hTail (by positivity : 0 ≤ w*
    ‖(positionRatio q L n)⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2-
      (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (SourceNormalizationJetsC1.time tinObs (tau q L n) sObs)).2.2)‖)
  have hMul2 := mul_le_mul_of_nonneg_right hTail (by positivity : 0 ≤ Cevt*(positionRatio q L n)^2*H+64)
  nlinarith only [hBudget,hMul1,hMul2]

/-- A genuine adjacent outgoing donor and strictly deeper original stages
pay the actual tail even at observer zero; no n-1 truncated coverage index. -/
theorem original_tail_all {q L B δ Cgeometry K a T t : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hK : 16 ≤ K) (hn : n+1 ≤ N)
    (ha : 0 ≤ a) (hT : T ≤ 1) (ht : t ∈ Icc a T)
    (p : Parameters q L B N) (v₀ : VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)}
    (heT : TriggeredHierarchyEulerParameterFamily.TagData p v₀ eT) (ψ : ℝ)
    (hQuiet : NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (hCover : ActivatedCoverage q L δ Cgeometry K a T N n (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ))
    (hAdjacent : PresectionReceiverTail.OutgoingAt q L δ Cgeometry K t N n (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ)) :
    tailWeight q L t N n (QuietHierarchyInitialCarrier.tag eQ p)+
      tailWeight q L t N n (TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ) ≤
      epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hGamma : 0 ≤ Gamma q L (n+1) := (Gamma_pos q L (n+1)).le
  have hDeep := ActivatedDeepGradientTails.envelopes_at hK p v₀ heT ψ hCover ht
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Cgeometry) hK
  have hAdj : groupedCost μ (n+1) t ≤ costCoefficient Cgeometry K*((d q L (n+1))^2+Gamma q L (n+1)*t) ∧
      ‖impulse q L μ (n+1) t‖ ≤ impulseCoefficient Cgeometry K*h L^beta q*R L n^(nu q-3)*
        (Gamma q L (n+1)*(d q L (n+1))^2*t+(Gamma q L (n+1))^2*t^2) := by
    rcases hAdjacent with ⟨T₁,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,v,u,rot,hT₁,hta,hso,hR,hC₀,hC,hEnd,hv,hTime,hOut,hFull⟩
    have hh := outgoing_at_time hn hT₁ hK hR hta hso hEnd p v₀ heT ψ u rot hOut hFull v hv
    dsimp only at hh
    rw [hTime] at hh
    obtain ⟨hCost,hImpulse⟩ := coefficients_mono (K:=K) hC₀ hC
    exact ⟨hh.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCost (by positivity)),hh.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hImpulse
        (Real.rpow_pos_of_pos (h_pos L) (beta q)).le) (Real.rpow_pos_of_pos (R_pos L n) (nu q-3)).le) (by positivity))⟩
  have hAll (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) :
      groupedCost μ j t ≤ costCoefficient Cgeometry K*((d q L j)^2+Gamma q L j*t) ∧
      ‖impulse q L μ j t‖ ≤ impulseCoefficient Cgeometry K*h L^beta q*R L (j-1)^(nu q-3)*
        (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2) := by
    by_cases hja : j=n+1
    · subst j
      simpa only [Nat.add_sub_cancel] using hAdj
    · have hd : j ∈ Finset.Ico (n+2) (N+1) := by
        obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega,hhi⟩
      exact ⟨(hDeep j hd).2.2.1,(hDeep j hd).2.2.2⟩
  have hI := HierarchyNeutralTailWeights.impulse_bound hq hL hCI ht0 n N
    (fun j=>‖impulse q L μ j t‖) (fun j hj=>(hAll j hj).2)
  have hB := HierarchyNeutralTailWeights.cost_bound hq hL hCB ht0 n N
    (fun j=>groupedCost μ j t) (fun j hj=>(hAll j hj).1)
  have hTrig : tailWeight q L t N n μ ≤ epsilon q L n*
      (32*impulseCoefficient Cgeometry K*(t/tau q L n+(t/tau q L n)^2)+192*costCoefficient Cgeometry K*(1+t/tau q L n)) := by
    unfold tailWeight
    nlinarith only [hI,hB]
  have hQ := quiet_weight (n:=n) hq hL hQuiet ⟨ht0,ht.2.trans hT⟩
  exact (add_le_add hQ hTrig).trans_eq (by unfold ActualCoarseUpperPhaseIntegral.forcing;ring)

/-- Actual original tags and the proved query supply the weighted impulse
row. Adjacent and strictly deep material stages remain genuine explicit
packets; no assigned derivative/Dini/tail/comparison bound enters. -/
theorem at_query_from_original
    {q L B δ rn a T t tinObs sObs κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt Cc Cv w H Cgeometry K : ℝ}
    {n N : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hK : 16 ≤ K) (hn : n+1 ≤ N) (hCy : 0 ≤ Cy) (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (hw : w ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hT : T ≤ 1) (ht : t ∈ Icc a T)
    (htOpen : t ∈ Ioo (0:ℝ) T) (hAge : t/tau q L n ≤ H)
    (p : Parameters q L B N) (v₀ : VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)}
    (heT : TriggeredHierarchyEulerParameterFamily.TagData p v₀ eT) (ψ : ℝ)
    (hQuiet : NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (hCover : ActivatedCoverage q L δ Cgeometry K a T N n (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ))
    (hAdjacent : PresectionReceiverTail.OutgoingAt q L δ Cgeometry K t N n (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ)) :
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    HierarchyQuietSelectedCommonLowerJetsC1.ActualParameterJetsData q L T n N Ω μ Φ →
    HierarchyMatchedLowerMeanBallDerivativesC1.MeanBallDerivativeData q L T κ Λ τStar strength μ n G →
    HierarchyMatchedLowerCenteredFieldC1.CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G →
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G →
    FineConfigurationData Cc q L T n μ Φ →
    (∀ j : Fin n,eta q L j ≤ 1) → (∀ j : Fin n,t/tau q L j ≤ τStar) →
    (∀ h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox) →
    (∀ h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16) →
    (∀ h,CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)) →
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) →
    ∀ Z : Fin 2 → Plane, FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)) →
    HierarchyQuietSelectedAlignedMeanC1.SelectedSharpFinePatchData q L rn T n N Ω μ →
    (∀ h : Fin 2,(∑ i : Fin 4,variance (μ h n i t)) ≤ 8*Cv*(Scales.a q L n)^2) →
    time tinObs (tau q L n) sObs=t →
    let A := tau q L n*h L^beta q
    let pₙ := positionRatio q L n
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    let Ef := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let xi := fun s => pₙ⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time tinObs (tau q L n) s)).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time tinObs (tau q L n) s)).2.2)
    let Ptail := epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n)
    HierarchyQuietSelectedCommonLowerJetsC1.ActualParameterJetsData q L T n N Ω μ Φ ∧
    HierarchyMatchedLowerMeanBallDerivativesC1.MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    HierarchyMatchedLowerCenteredFieldC1.CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    FineConfigurationData Cc q L T n μ Φ ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)) ∧
    HierarchyQuietSelectedAlignedMeanC1.SelectedSharpFinePatchData q L rn T n N Ω μ ∧
    ∃ v : Plane, HasDerivAt xi v sObs ∧ deriv xi sObs=v ∧
      ‖v‖ ≤ ReceiverActualImpulseRow.budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G ∧
      (∀ ε > 0,∀ᶠ h : ℝ in nhdsWithin (0:ℝ) (Ioi 0),
        (‖xi (sObs+h)‖-‖xi sObs‖)/h < ReceiverActualImpulseRow.budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G+ε) ∧
      w*‖v‖ ≤ (32*A+Ptail)*(w*‖xi sObs‖)+
        (135168*A*(5+4*Cy)*Cevt*pₙ^2*H+(368640+12288*Cy)*A)*(w*E)+
        2048*Cc*A*(w*Ef)+Ptail*(Cevt*pₙ^2*H+64)+2048*Cv*pₙ^2*(eta q L n)^2 := by
  dsimp only
  intro Φ G hJets hMean hCentered hActual hFine hEta hClock hBox hOff hAxes hScaled Z hUpper hSharp hVar hObs
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p v₀ eT ψ
  have htC : t ∈ Icc (0:ℝ) T := ⟨ha.trans ht.1,ht.2⟩
  obtain ⟨_,_,_,_,_,_,_,v,hD,hDe,hNorm,hSlope⟩ := ReceiverActualImpulseRow.at_query
    hq hL hScale hCy Ω μ Φ G hJets hMean hCentered hActual hEta htOpen hClock hBox hOff hAxes hScaled Z hUpper hSharp hObs
  have hTail := original_tail_all hq hL hK hn ha hT ht p v₀ eQ heT ψ hQuiet hCover hAdjacent
  have hTail' : tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤
      epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
    simpa only [μ,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide] using hTail
  have hPrice := with_majorant (tinObs:=tinObs) (sObs:=sObs) (κ:=κ) (Λ:=Λ)
    hCy hEvt hCv hw htC hAge μ Φ G hFine Z hUpper hVar hTail'
  refine ⟨hJets,hMean,hCentered,hActual,hFine,hScaled,hUpper,hSharp,v,hD,hDe,hNorm,hSlope,?_⟩
  exact (mul_le_mul_of_nonneg_left hNorm hw.1).trans hPrice

end EulerLean.Patch.ReceiverImpulseNumericalPrice
