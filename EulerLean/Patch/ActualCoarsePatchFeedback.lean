import EulerLean.Patch.ActualCoarseNthPhaseIntegral

/-! Source49: numerical payment of the genuine original coarse patch rows.
The SAME previously produced gradient/shape/phase packets are used together.
Both original variance stops and actual quiet/activated moment tails pay the
source terms. Every donor keeps its original physical age. The remaining
coarse feedback has one small threshold before all indices and cutoffs.

The conclusions concern the physical averaging corrections defined below.
Their identification with the native centroid-jet residual, the complete
coarse chart equation and triangular closure are separate obligations.
All existing graph, variance and material-coverage guards remain literal. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarsePatchFeedback
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCoarseComparisonC1 MatchedOutgoingNeutralEnvelopes
open ActivatedLargerObserverTailBounds ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

def absoluteConstant : ℝ :=
  4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3

/-- Fixed before any index or cutoff. -/
def feedbackCoefficient (M C Cy Cp : ℝ) : ℝ :=
  Cp*(4*C*M+3244032+2359296*Cy+absoluteConstant+
    C*(24576*Cy+12976128)+C*(2171904+9216*Cy))

private theorem numerical_payment {M C Cy Cp Cfine Cv x y z p e E F V B G P : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCp : 0 ≤ Cp)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (0:ℝ) 1)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hV : V ≤ 16*Cv)
    (hGrad : G ≤ (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cfine*p^3*F+5632*e^2*V+4*B)
    (hPatch : P ≤ Cp*((4*C*M+3244032+2359296*Cy+absoluteConstant)*x*z^2*E+C*z^4*G)) :
    P ≤ feedbackCoefficient M C Cy Cp*(x+y)*E+
      Cp*C*(256*Cfine*p^3*F+90112*Cv*e^2+4*B) := by
  let A := 4*C*M+3244032+2359296*Cy+absoluteConstant
  let D := 24576*Cy+12976128
  let Q := 2171904+9216*Cy
  have habs : 0 ≤ absoluteConstant := by unfold absoluteConstant HierarchyCentroidAverage.hessianConstant; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hFirst : A*x*z^2*E ≤ A*x*E := by
    nlinarith only [mul_nonneg hA hx,mul_le_mul_of_nonneg_left hz2 (mul_nonneg (mul_nonneg hA hx) hE)]
  have hSecond : C*z^4*G ≤ C*G := by
    nlinarith only [mul_le_mul_of_nonneg_left hz4 (mul_nonneg hC hG)]
  have hGrad' : G ≤ (Q*y+D*x)*E+256*Cfine*p^3*F+90112*Cv*e^2+4*B := by
    have hTiny : (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E ≤
        (Q*y+D*x)*E := by
      have hh := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ 12976128*x*E)
      dsimp only [Q,D]
      nlinarith only [hh]
    have hv := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 5632*e^2)
    linarith only [hGrad,hTiny,hv]
  have hPaid : P ≤ Cp*(A*x*E+C*((Q*y+D*x)*E+256*Cfine*p^3*F+90112*Cv*e^2+4*B)) :=
    hPatch.trans (mul_le_mul_of_nonneg_left
      (add_le_add hFirst (hSecond.trans (mul_le_mul_of_nonneg_left hGrad' hC))) hCp)
  have hCross : (A+C*Q+C*D)*(x+y)*E ≥ (A*x+C*(Q*y+D*x))*E := by
    nlinarith only [mul_nonneg (mul_nonneg hA hy) hE,
      mul_nonneg (mul_nonneg (mul_nonneg hC hQ) hx) hE,
      mul_nonneg (mul_nonneg (mul_nonneg hC hD) hy) hE]
  have hBound := mul_le_mul_of_nonneg_left hCross hCp
  dsimp only [feedbackCoefficient,A,D,Q] at *
  nlinarith only [hPaid,hBound]

/-- Every genuinely coarser native clock is uniformly small in the same L. -/
theorem clock_ratio {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) {j n : ℕ} (hj : j < n) :
    tau q L n/tau q L j ≤ Real.exp (-alpha q*L) := by
  rw [tau_div_tau_eq_exp]
  apply Real.exp_le_exp.mpr
  have hjn : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hSquare : 1 ≤ (n:ℝ)^2-(j:ℝ)^2 := by nlinarith only [hjn,hj0,hn]
  nlinarith only [mul_nonneg (alpha_pos hq).le hL,hSquare]

/-- A single threshold pays any already fixed coarse feedback coefficient. -/
theorem eventually_feedback {q C ε : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j n : ℕ, j < n →
      C*(tau q L n/tau q L j+tau q L n*h L^beta q) < ε := by
  have hA := alpha_pos hq
  have hB := beta_pos hq
  have hr : Tendsto (fun L : ℝ => Real.exp (-alpha q*L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hA))
  have hb : Tendsto (fun L : ℝ => h L^beta q) atTop (𝓝 0) := by
    have hh := (Real.continuous_rpow_const hB.le).tendsto (0:ℝ)
    simpa only [Function.comp_def,Real.zero_rpow hB.ne',h] using
      hh.comp Real.tendsto_exp_neg_atTop_nhds_zero
  have hMaj : Tendsto (fun L : ℝ => C*(Real.exp (-alpha q*L)+h L^beta q)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hr.add hb).const_mul C
  have hSmall := hMaj.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (0:ℝ),hSmall] with L hL hSmall
  intro j n hj
  have hτ : tau q L n ≤ 1 := by
    rw [tau_eq_exp]
    apply Real.exp_le_one_iff.mpr
    nlinarith only [mul_nonneg hL (add_nonneg (delta_pos hq).le
      (mul_nonneg hA.le (sq_nonneg (n:ℝ))))]
  have hCost : tau q L n*h L^beta q ≤ h L^beta q :=
    mul_le_of_le_one_left (Real.rpow_nonneg (h_pos L).le _) hτ
  exact (mul_le_mul_of_nonneg_left (add_le_add (clock_ratio hq hL hj) hCost) hC).trans_lt (by
    simpa only [add_zero,mul_zero] using hSmall)

/-- Apply the single threshold to the actual already-fixed patch constants. -/
theorem eventually_patch_feedback {q M C Cy Cp ε : ℝ} (hq : 3 ≤ q)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCp : 0 ≤ Cp) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j n : ℕ, j < n →
      feedbackCoefficient M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q) < ε := by
  have habs : 0 ≤ absoluteConstant := by unfold absoluteConstant HierarchyCentroidAverage.hessianConstant; positivity
  exact eventually_feedback hq (by unfold feedbackCoefficient; positivity) hε

/-- Exact integration of the genuine original-age polynomial source, including U=0. -/
theorem source_integral (Cgeometry K s₀ U : ℝ) :
    IntervalIntegrable (fun s => ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (s₀+s)) volume 0 U ∧
    (∫ s in 0..U, ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (s₀+s))=
      32*(impulseCoefficient Cgeometry K+HierarchyQuietSelectedNeutralUpperC1.impulseConstant)*
        ((s₀+s₀^2)*U+(1+2*s₀)*U^2/2+U^3/3)+
      192*costCoefficient Cgeometry K*((1+s₀)*U+U^2/2)+
      192*HierarchyQuietSelectedNeutralUpperC1.costConstant*U := by
  let A := 32*(impulseCoefficient Cgeometry K+HierarchyQuietSelectedNeutralUpperC1.impulseConstant)
  let B := 192*costCoefficient Cgeometry K
  let C := 192*HierarchyQuietSelectedNeutralUpperC1.costConstant
  let P := fun s : ℝ => A*((s₀+s)^2/2+(s₀+s)^3/3)+B*((1+s₀)*s+s^2/2)+C*s
  have hD (s : ℝ) : HasDerivAt P (ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (s₀+s)) s := by
    have hx := (hasDerivAt_id s).const_add s₀
    convert! (((((hx.pow 2).div_const 2).add ((hx.pow 3).div_const 3)).const_mul A).add
      ((((hasDerivAt_id s).const_mul (1+s₀)).add (((hasDerivAt_id s).pow 2).div_const 2)).const_mul B)).add
      ((hasDerivAt_id s).const_mul C) using 1
    dsimp only [P,A,B,C,ActualCoarseUpperPhaseIntegral.forcing,id_eq]
    ring
  have hI : IntervalIntegrable (fun s => ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (s₀+s)) volume 0 U :=
    (show Continuous (fun s => ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (s₀+s)) by
      unfold ActualCoarseUpperPhaseIntegral.forcing; fun_prop).intervalIntegrable _ _
  refine ⟨hI,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) hI]
  dsimp only [P,A,B,C]
  ring

/-- The two literal tails in the existing full-gradient packet are paid by
their actual quiet and activated suppliers, at the SAME absolute time. -/
theorem original_tail {q L B δ Cgeometry K a T t : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hn : 1 ≤ n) (ha : 0 ≤ a) (hT : T ≤ 1)
    (p : Parameters q L B N) (v : VortexState)
    (eQ : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (heT : TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ : ℝ)
    (hQuiet : HierarchyQuietSelectedNeutralUpperC1.NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (hCover : ActivatedCoverage q L δ Cgeometry K a T N (n-1) (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ))
    (ht : t ∈ Icc a T)
    (hMacro : ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (eT ψ).vorticity t+(R L j:Plane))
        (δ*R L j) → TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ j i t x=0) :
    tailWeight q L t N n (QuietHierarchyInitialCarrier.tag eQ p)+
      tailWeight q L t N n (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ) ≤
      epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
  have hQT := quiet_weight (n:=n) hq hL hQuiet (show t ∈ Icc (0:ℝ) 1 from ⟨ha.trans ht.1,ht.2.trans hT⟩)
  let x := TransportedCanonicalReference.reference 1 (eT ψ).vorticity t+(R L n:Plane)
  have hx : x ∈ Metric.closedBall x (2*δ*R L n) := by
    simp only [Metric.mem_closedBall,dist_self]
    exact mul_nonneg (mul_nonneg (by norm_num) hδ) (R_pos L n).le
  obtain ⟨_,_,_,_,_,_,_,hTail,_,_,_⟩ := ActivatedLargerObserverTailBounds.at_time hq hL hδ hδmax hK hn
    le_rfl ha hT p v heT ψ hCover ht x hMacro hx
  dsimp only [ActualCoarseUpperPhaseIntegral.forcing]
  linarith only [hQT,hTail]

/-- The physical averaging remainder, with its three signed companions. -/
def pointRemainder (q L : ℝ) (N j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (i : Fin 4) : Plane :=
  let b := fun l => center (μ j l t)
  (∫ x : Plane, μ j i t x • HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ k l t) x)-
    (HierarchyExteriorFiniteGradient.field q L N j strength (fun k l => μ k l t) (b i)+
      ∑ l ∈ Finset.univ.erase i, (Gamma q L j*strength l) • kernel (b i-b l))

def shapeCorrection (q L : ℝ) (N n j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (p : FullChartSmooth.Parameters) (t : ℝ) : SourceShapeProjection.Shape :=
  SourceShapePatchComparison.action p ((tau q L n/d q L j) • pointRemainder q L N j μ t)

def phaseCorrection (q L : ℝ) (N n j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (p : FullChartSmooth.Parameters) (t : ℝ) : ℝ :=
  HierarchySourcePhaseResidualC1.patch p ((tau q L n/d q L j) • pointRemainder q L N j μ t)

/-- Both actual packet rows inherit the small coarse feedback coefficient.
The two actual tails remain literal here and are paid by original_tail. -/
theorem from_packets {q L T κ Λ τStar Cy Cfine M C Caction Cphase Cv : ℝ} {N n : ℕ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hAction : 0 ≤ Caction) (hPhase : 0 ≤ Cphase)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hFull : PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _ => N) μ n Φ G)
    (hShape : CoarseShapePatchData q L T κ Λ (1/8) M C τStar Cy Caction (fun _ => N) strength μ n Φ G)
    (hPatch : CoarsePhasePatchData q L T κ Λ (1/8) M C τStar Cy Cphase (fun _ => N) strength μ n Φ G)
    (j : Fin n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (hClock : ∀ k : Fin n, t/tau q L k ≤ τStar)
    (hEta : eta q L j ≤ 1)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) :
    let p := fun h => actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let B := tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1)
    let price := fun Cp => feedbackCoefficient M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q)*E+
      Cp*C*(256*Cfine*(positionRatio q L n)^3*F+90112*Cv*(eta q L n)^2+4*B)
    ‖shapeCorrection q L N n j (μ 1) (p 1) t-shapeCorrection q L N n j (μ 0) (p 0) t‖ ≤ price Caction ∧
    |phaseCorrection q L N n j (μ 1) (p 1) t-phaseCorrection q L N n j (μ 0) (p 0) t| ≤ price Cphase := by
  dsimp only
  let p := fun h => actualParameters q L (μ h) j (Φ j.castSucc h) t
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let B := tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1)
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let D := tau q L n*(∑ i : Fin 4, TranslatedGradientDifference.norm (d q L j/8)
    (fun s => HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ 0 k l s))
    (fun s => HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ 1 k l s))
    (fun s => center (μ 0 j i s)) (fun s => center (μ 1 j i s)) t)
  have hE : 0 ≤ E := by unfold E coordinateMaximum; positivity
  have hD : 0 ≤ D := by
    apply mul_nonneg (tau_pos q L n).le
    exact Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hV : V ≤ 16*Cv := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hRaw := (hFull j t ht hClock).2
  have hMean (b : Fin 4 → Plane) : SourceRigidResidual.mean b=Vortex.centroid (b 0) (b 1) (b 2) (b 3) := by
    simp only [SourceRigidResidual.mean,Vortex.centroid]
  simp only [show ((1/2:ℝ)/4)=1/8 by norm_num,show d q L j*(1/8)=d q L j/8 by ring] at hRaw
  have hGrad : D ≤ (4*((542720+2048*Cy)*(tau q L n*h L^beta q)+
      (6144*Cy+3244032*(eta q L j)^2)*(tau q L n/tau q L j))+1024*(1+Cy)*(tau q L n*h L^beta q))*E+
      256*Cfine*(positionRatio q L n)^3*F+5632*(eta q L n)^2*V+4*B := by
    simpa only [D,E,F,V,B,tailWeight,HierarchyQuietSelectedNeutralUpperC1.impulse,
      HierarchyQuietSelectedNeutralUpperC1.groupedCost,hMean] using hRaw
  have hS := hShape j t ht hClock
  have hP := (hPatch j t ht hClock).2.2.2.2.2
  have hS' : ‖shapeCorrection q L N n j (μ 1) (p 1) t-shapeCorrection q L N n j (μ 0) (p 0) t‖ ≤
      Caction*((4*C*M+3244032+2359296*Cy+absoluteConstant)*(tau q L n/tau q L j)*(eta q L j)^2*E+
        C*(eta q L j)^4*D) := by
    convert! hS using 1
    dsimp only [shapeCorrection,pointRemainder,p,D,E,absoluteConstant]
    congr 2
    simp only [show d q L j*(1/8)=d q L j/8 by ring]
    ring
  have hP' : |phaseCorrection q L N n j (μ 1) (p 1) t-phaseCorrection q L N n j (μ 0) (p 0) t| ≤
      Cphase*((4*C*M+3244032+2359296*Cy+absoluteConstant)*(tau q L n/tau q L j)*(eta q L j)^2*E+
        C*(eta q L j)^4*D) := by
    convert! hP using 1
    dsimp only [phaseCorrection,pointRemainder,p,D,E,absoluteConstant]
    congr 2
    simp only [show d q L j*(1/8)=d q L j/8 by ring]
    ring
  exact ⟨numerical_payment hM hC hCy hAction (div_pos (tau_pos q L n) (tau_pos q L j)).le
      (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _))
      ⟨(eta_pos q L j).le,hEta⟩ hE hD hV hGrad hS',
    numerical_payment hM hC hCy hPhase (div_pos (tau_pos q L n) (tau_pos q L j)).le
      (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _))
      ⟨(eta_pos q L j).le,hEta⟩ hE hD hV hGrad hP'⟩

/-- Original finite quiet/triggered histories pay every term by the genuine
same-family packets, BOTH variance stops and actual covered donor sections.
Only the named physical point corrections are asserted, not a replacement
of the native chart remainder or a completed triangular comparison. -/
theorem on_original_histories {q L B δ T a t Cgeometry K κ Λ τStar Cy Cfine M C Caction Cphase Cv : ℝ}
    {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hn : 1 ≤ n) (ha : 0 ≤ a) (hT : T ≤ 1)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hAction : 0 ≤ Caction) (hPhase : 0 ≤ Cphase)
    (p : Parameters q L B N) (v : VortexState)
    (eQ : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (heT : TriggeredHierarchyEulerParameterFamily.TagData p v eT) (ψ : ℝ)
    (hQuiet : HierarchyQuietSelectedNeutralUpperC1.NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (hCover : ActivatedCoverage q L δ Cgeometry K a T N (n-1) (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ))
    (ht : t ∈ Icc a T)
    (hMacro : ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (eT ψ).vorticity t+(R L k:Plane))
        (δ*R L k) → TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ k i t x=0) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
      (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ),
    PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine (fun _ => N) μ n Φ G →
    CoarseShapePatchData q L T κ Λ (1/8) M C τStar Cy Caction (fun _ => N) strength μ n Φ G →
    CoarsePhasePatchData q L T κ Λ (1/8) M C τStar Cy Cphase (fun _ => N) strength μ n Φ G →
    ∀ j : Fin n, (∀ k : Fin n, t/tau q L k ≤ τStar) → eta q L j ≤ 1 →
    (∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(Scales.a q L n)^2) →
    let P := fun h => actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E := coordinateMaximum q L κ Λ μ n Φ G t
    let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let price := fun Cp => feedbackCoefficient M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q)*E+
      Cp*C*(256*Cfine*(positionRatio q L n)^3*F+90112*Cv*(eta q L n)^2+
        4*epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n))
    ‖shapeCorrection q L N n j (μ 1) (P 1) t-shapeCorrection q L N n j (μ 0) (P 0) t‖ ≤ price Caction ∧
    |phaseCorrection q L N n j (μ 1) (P 1) t-phaseCorrection q L N n j (μ 0) (P 0) t| ≤ price Cphase := by
  dsimp only
  intro Φ G hFull hShape hPatch j hClock hEta hVar
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
  have hOld := from_packets hM hC hCy hAction hPhase μ Φ G hFull hShape hPatch j t
    ⟨ha.trans ht.1,ht.2⟩ hClock hEta hVar
  have hTail := original_tail hq hL hδ hδmax hK hn ha hT p v eQ heT ψ hQuiet hCover ht hMacro
  have hTail' : tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤
      epsilon q L n*ActualCoarseUpperPhaseIntegral.forcing Cgeometry K (t/tau q L n) := by
    simpa only [μ,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide] using hTail
  have hPayment (Cp : ℝ) (hCp : 0 ≤ Cp) :=
    mul_le_mul_of_nonneg_left hTail' (show 0 ≤ Cp*C*4 by positivity)
  dsimp only [μ] at hOld hPayment
  constructor
  · exact hOld.1.trans (by nlinarith only [hPayment Caction hAction])
  · exact hOld.2.trans (by nlinarith only [hPayment Cphase hPhase])

end EulerLean.Patch.ActualCoarsePatchFeedback
