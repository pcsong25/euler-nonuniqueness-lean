import EulerLean.Patch.ActualCoarseCoordinateContinuity

/-! Source49--50: numerical payment of the EXISTING genuine full coarse
parameter slope. Every internal/common/nth/upper/patch contribution is
retained, including the offset row, before its two original moment tails
are paid. This does not produce common stopped stage availability. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseCombinedPayment
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open SelectedFullyPaidCoarseSlopeHelper
open scoped ENNReal Topology

private theorem scalar_payment {M C Cy W K J P R H Cf Cv Cc x y z p e E F Q V B Tail G : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hW : 0 ≤ W)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hP : 0 ≤ P) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (0:ℝ) 1) (hp : 0 ≤ p)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hTail : 0 ≤ Tail)
    (hQ : Q ≤ 4*Cc*F) (hV : V ≤ 16*Cv) (hB : B ≤ Tail)
    (hG : G ≤ (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cf*p^3*F+5632*e^2*V+4*B) :
    let A := 4*C*M+3244032+2359296*Cy+ActualCoarsePatchFeedback.absoluteConstant
    x*K*E+J*y*E+P*p^3*Q+R*e^2*V+H*B+W*(A*x*z^2*E+C*z^4*G) ≤
      (K+J+ActualCoarsePatchFeedback.feedbackCoefficient M C Cy W)*(x+y)*E+
      (4*Cc*P+256*W*C*Cf)*p^3*F+(16*Cv*R+90112*W*C*Cv)*e^2+(H+4*W*C)*Tail := by
  dsimp only
  let A := 4*C*M+3244032+2359296*Cy+ActualCoarsePatchFeedback.absoluteConstant
  let D := 24576*Cy+12976128
  let S := 2171904+9216*Cy
  let Z := 256*Cf*p^3*F+90112*Cv*e^2+4*Tail
  let Major := (S*y+D*x)*E+Z
  have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
    unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
    positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hMajor : 0 ≤ Major := by dsimp only [Major,Z]; positivity
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hGrad : G ≤ Major := by
    have hTiny : (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E ≤
        (S*y+D*x)*E := by
      have hh := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 12976128*x*E by positivity)
      dsimp only [S,D]
      nlinarith only [hh]
    have hv := mul_le_mul_of_nonneg_left hV (show 0 ≤ 5632*e^2 by positivity)
    have hb := mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 4 by norm_num)
    dsimp only [Major,Z]
    linarith only [hG,hTiny,hv,hb]
  have hFirst : A*x*z^2*E ≤ A*x*E := by
    nlinarith only [mul_le_mul_of_nonneg_left hz2 (mul_nonneg (mul_nonneg hA hx) hE)]
  have hSecond : C*z^4*G ≤ C*Major :=
    (mul_le_mul_of_nonneg_left hGrad (by positivity : 0 ≤ C*z^4)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hz4 (mul_nonneg hC hMajor)])
  have hCost : W*(A*x*z^2*E+C*z^4*G) ≤
      ActualCoarsePatchFeedback.feedbackCoefficient M C Cy W*(x+y)*E+W*C*Z := by
    have hBase := mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hW
    have hCross : (A+C*S+C*D)*(x+y)*E ≥ (A*x+C*(S*y+D*x))*E := by
      nlinarith only [mul_nonneg (mul_nonneg hA hy) hE,
        mul_nonneg (mul_nonneg (mul_nonneg hC hS) hx) hE,
        mul_nonneg (mul_nonneg (mul_nonneg hC hD) hy) hE]
    have hh := mul_le_mul_of_nonneg_left hCross hW
    dsimp only [ActualCoarsePatchFeedback.feedbackCoefficient,A,D,S,Major] at *
    nlinarith only [hBase,hh]
  have hOther : x*K*E+J*y*E ≤ (K+J)*(x+y)*E := by
    nlinarith only [mul_nonneg (mul_nonneg hK hy) hE,mul_nonneg (mul_nonneg hJ hx) hE]
  have hFine := mul_le_mul_of_nonneg_left hQ (show 0 ≤ P*p^3 by positivity)
  have hVar := mul_le_mul_of_nonneg_left hV (show 0 ≤ R*e^2 by positivity)
  have hTail' := mul_le_mul_of_nonneg_left hB hH
  have hSum := add_le_add (add_le_add (add_le_add (add_le_add hOther hFine) hVar) hTail') hCost
  dsimp only [A,Z] at hSum ⊢
  exact hSum.trans_eq (by ring)

/-- One fixed coefficient, before all hierarchy indices and cutoffs. -/
def rowFeedback (M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear : ℝ) : ℝ :=
  Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase)+
    ((Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy)+
      (320*(Cs+Cp)+128*Cc+1024)+64*(Cs+Cp+2*Cc))+
    ActualCoarsePatchFeedback.feedbackCoefficient M C Cy (Caction+Cpatch+2)

/-- The source p_n^3 and eta_n^2 remain literal; Tail is the original
quiet PLUS triggered moment expression, or its genuine numerical bound. -/
def rowPrice (q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine Cv : ℝ)
    (n j : ℕ) (E F Tail : ℝ) : ℝ :=
  rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear*
      (tau q L n/tau q L j+tau q L n*h L^beta q)*E+
    (4*Cc*(16*(Cs+Cp)+64)+256*(Caction+Cpatch+2)*C*Cfine)*(positionRatio q L n)^3*F+
    (16*Cv*(1408*(Cs+Cp)+5632)+90112*(Caction+Cpatch+2)*C*Cv)*(eta q L n)^2+
    (Cs+Cp+4+4*(Caction+Cpatch+2)*C)*Tail

/-- Pay the ENTIRE existing physical full-vector slope budget. The fine
configuration row is its already proved output, BOTH variance stops are
honest working stops, and the two moment tails remain explicit. -/
theorem gradient_budget {q L T κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine Cv Tail : ℝ} {n N : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph)
    (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc)
    (hCentral : 0 ≤ Ccentral) (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv) (hTail : 0 ≤ Tail)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (j : Fin n) (ht : t ∈ Icc (0:ℝ) T) (hEta : eta q L j ≤ 1)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hB : ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
      ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤ Tail) :
    gradientBudget q L κ Λ t M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine
      n N j μ Φ G ≤
    rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine Cv n j
      (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ Tail := by
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let B := ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
    ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1)
  have hE : 0 ≤ E := by unfold E coordinateMaximum; positivity
  have hQ : Q ≤ 4*Cc*F := (hFine t ht).2.2.2.2.2.2
  have hV : V ≤ 16*Cv := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hRaw := scalar_payment (M:=M) (C:=C) (Cy:=Cy) (W:=Caction+Cpatch+2)
    (K:=Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase))
    (J:=(Csh+Cph)*(32+135168*(6+4*Cy))+64*Cy+540672*(6+4*Cy)+
      (320*(Cs+Cp)+128*Cc+1024)+64*(Cs+Cp+2*Cc))
    (P:=16*(Cs+Cp)+64) (R:=1408*(Cs+Cp)+5632) (H:=Cs+Cp+4)
    (Cf:=Cfine) (Cc:=Cc) (x:=tau q L n/tau q L j) (y:=tau q L n*h L^beta q)
    (z:=eta q L j) (p:=positionRatio q L n) (e:=eta q L n) (E:=E) (F:=F) (Q:=Q) (V:=V) (B:=B)
    (G:=gradientControl q L κ Λ t Cy Cfine n N j μ Φ G)
    hM hC hCy (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hFineC hCv (div_pos (tau_pos q L n) (tau_pos q L j)).le
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _))
    ⟨(eta_pos q L j).le,hEta⟩ (positionRatio_pos q L n).le hE (norm_nonneg _) hTail hQ hV hB (by
      dsimp only [gradientControl,E,F,V,B,ActivatedLargerObserverTailBounds.tailWeight,
        HierarchyQuietSelectedNeutralUpperC1.impulse,HierarchyQuietSelectedNeutralUpperC1.groupedCost]
      exact le_rfl)
  exact hRaw

/-- A single eventual threshold pays the fixed coefficient before ALL
coarse/receiver indices. No finite family or phase is selected here. -/
theorem eventually_feedback {q M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear ε : ℝ}
    (hq : 3 ≤ q) (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph)
    (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc)
    (hCentral : 0 ≤ Ccentral) (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j n : ℕ, j < n →
      rowFeedback M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear*
        (tau q L n/tau q L j+tau q L n*h L^beta q) < ε := by
  have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
    unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant
    positivity
  apply ActualCoarsePatchFeedback.eventually_feedback hq _ hε
  unfold rowFeedback ActualCoarsePatchFeedback.feedbackCoefficient
  positivity

/-- Genuine original quiet/triggered finite histories pay BOTH material
tails at the same original t. The existing full-vector physical slope
packet supplies the real derivative; no gradient or comparison conclusion
is introduced as an ordinary premise. All stopped working guards remain. -/
theorem on_original_histories {q L B δ T a t Cgeometry K κ Λ τStar M C Cy Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral CqShape CqPhase Clinear Cfine Cv : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hn : 1 ≤ n) (ha : 0 ≤ a) (hT : T ≤ 1)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCsh : 0 ≤ Csh) (hCph : 0 ≤ Cph)
    (hAction : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch) (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc)
    (hCentral : 0 ≤ Ccentral) (hQShape : 0 ≤ CqShape) (hQPhase : 0 ≤ CqPhase) (hLinear : 0 ≤ Clinear)
    (hFineC : 0 ≤ Cfine) (hCv : 0 ≤ Cv)
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState)
    (eQ : ∀ p : QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (heT : TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ : ℝ)
    (hQuiet : HierarchyQuietSelectedNeutralUpperC1.NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (hCover : ActivatedDeepGradientTails.ActivatedCoverage q L δ Cgeometry K a T N (n-1) (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ))
    (ht : t ∈ Icc a T) (htO : t ∈ Ioo (0:ℝ) T)
    (hMacro : ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (eT ψ).vorticity t+(R L k:Plane))
        (δ*R L k) → TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ k i t x=0) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
      (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ),
    HierarchyQuietSelectedCoarseSlopeC1.CurrentGradientPaidSlopeData Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine
      Csh Cph Caction Cpatch Cy M C q L T κ Λ τStar n N Ω μ Φ G →
    HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ →
    ∀ j : Fin n, (∀ k : Fin n, t/tau q L k ≤ τStar) → eta q L j ≤ 1 →
    (∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(Scales.a q L n)^2) →
    ∀ tin s : ℝ, time tin (tau q L n) s=t →
    let path := fun h z => actualParameters q L (μ h) j (Φ j.castSucc h) (time tin (tau q L n) z)
    let price := rowPrice q L M C Cy Csh Cph Caction Cpatch Cs Cp Cc Ccentral CqShape CqPhase Clinear Cfine Cv n j
      (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
      (epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n))
    ‖deriv (fun z => path 1 z-path 0 z) s‖ ≤ price ∧
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      (‖path 1 (s+h)-path 0 (s+h)‖-‖path 1 s-path 0 s‖)/h < price+ε := by
  dsimp only
  intro Φ G hSlope hFine j hClock hEta hVar tin s hTime
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
  have hTail := ActualCoarsePatchFeedback.original_tail hq hL hδ hδmax hK hn ha hT p v eQ heT ψ
    hQuiet hCover ht hMacro
  have hTail' : ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
      ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1) ≤
      epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
    simpa only [μ,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide] using hTail
  obtain ⟨hCost,hImpulse,_,_⟩ := MatchedOutgoingNeutralEnvelopes.coefficients (Cgeometry:=Cgeometry) hK
  have hIC : 0 ≤ HierarchyQuietSelectedNeutralUpperC1.impulseConstant := by
    unfold HierarchyQuietSelectedNeutralUpperC1.impulseConstant; positivity
  have hCC : 0 ≤ HierarchyQuietSelectedNeutralUpperC1.costConstant := by
    norm_num [HierarchyQuietSelectedNeutralUpperC1.costConstant]
  have hAge : 0 ≤ t/tau q L n := div_nonneg htO.1.le (tau_pos q L n).le
  have hTail0 : 0 ≤ epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
    have hε := epsilon_pos (L_pos_of_log_eight_le hL) q n
    unfold ActualCoarseUpperPhaseIntegral.forcing
    positivity
  have hPaid := gradient_budget (κ:=κ) (Λ:=Λ) hM hC hCy hCsh hCph hAction hPatch hCs hCp hCc hCentral hQShape hQPhase
    hLinear hFineC hCv hTail0 μ Φ G hFine j (Ioo_subset_Icc_self htO) hEta hVar hTail'
  have hActual := (hSlope j t htO hClock tin s hTime).2
  refine ⟨hActual.1.trans hPaid,?_⟩
  intro ε hε
  filter_upwards [hActual.2 ε hε] with h hh
  exact hh.trans_le (add_le_add hPaid le_rfl)

end EulerLean.Patch.ActualCoarseCombinedPayment
