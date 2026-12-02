import EulerLean.Patch.OriginalCoarseLaterRows
import EulerLean.Patch.ReceiverMaterialSupremum
import EulerLean.Scales.ReceiverComparisonMargins

/-! Original later coarse cap, before the unweighted triangular absorption. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalCoarseUnweightedCaps
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedLowerShapeC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedCoarseSlopeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace HierarchyQuietSelectedAlignedMeanC1
open ReceiverFineWeightedIntegral ActivatedLargerObserverTailBounds ActivatedDeepGradientTails ReceiverImpulseWeightedIntegral
open ReceiverMaterialSupremum ActualCoarseUnweightedPrefix
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Scalar consumer of the genuine original prefix output. Every cap is
computed from the actual material paths on the same closed interval. -/
theorem material_maximum {q L κ Λ T te S b c V K e s₀ : ℝ} {n : ℕ}
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hV : 0 ≤ V) (hK : 0 ≤ K) (he : 0 ≤ e) (hs₀ : 0 ≤ s₀)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T)) :
    let D := actualDifference q L te n μ Φ
    let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)
    let p := positionRatio q L n
    let P := fun s => b*E s+c*p^3*‖D s‖+8*p^2*‖p⁻¹ • (D s).2.2‖+V+K*(e*(1+s₀+s)^2)
    let v := components q L κ Λ te S n μ Φ G (fun _=>0)
    let Y : NNReal := v.action+v.stable+v.coarse
    ContinuousOn P (Icc 0 S) →
    (∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ z in 0..s,P z) →
    (v.coarse:ℝ) ≤ E 0+S*(b*v.coarse+c*p^3*((v.expanding:ℝ)+Y+v.angle+p*v.impulse)+8*p^2*v.impulse+V)+
      K*e*(1+s₀)^2*(1+S)^3 := by
  dsimp only
  intro hPC hRow
  let D := actualDifference q L te n μ Φ
  let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)
  let p := positionRatio q L n
  let v := components q L κ Λ te S n μ Φ G (fun _=>0)
  let Y : NNReal := v.action+v.stable+v.coarse
  let FC : NNReal := v.expanding+Y+v.angle+p.toNNReal*v.impulse
  have hp : 0 < p := positionRatio_pos q L n
  have hZero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  obtain ⟨hDC,hEC⟩ := continuous_paths hte hEnd hClosed hCoarse
  have hCaps (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : E s ≤ v.coarse ∧ ‖D s‖ ≤ FC ∧ ‖p⁻¹ • (D s).2.2‖ ≤ v.impulse := by
    have h := component_bounds hte hS hEnd hClosed hCoarse hZero s (Ioo_subset_Icc_self hs)
    simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul] at h
    refine ⟨h.2.2.2.2.2.1,?_,h.2.2.2.2.1⟩
    have hf := h.2.2.2.2.2.2
    dsimp only [FC,Y]
    simp only [NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hp.le]
    dsimp only [v,D,p] at *
    linarith only [hf,(components q L κ Λ te S n μ Φ G (fun _=>0)).coarse.coe_nonneg]
  obtain ⟨_,u,hu,hMax,hBound⟩ := from_caps 2 hS hs₀ hb hc hp.le hV hK he hEC v.coarse FC v.impulse hPC hRow hCaps
    (fun _ _ => le_rfl)
  have hE0 (s : ℝ) : 0 ≤ E s := by unfold E coordinateMaximum;positivity
  apply (norm_le_iff hS hZero hEC).2
  intro s hs
  simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_zero,neg_zero,Real.exp_zero,one_mul,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s) from hE0 s)]
  have h := (hMax s hs).trans hBound
  simpa only [FC,Y,v,p,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hp.le] using h

/-- The genuinely empty coarser set has zero material maximum. -/
theorem zero_coarse (q L κ Λ te S : ℝ) (hS : 0 ≤ S)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 1 → Fin 2 → ℝ → ℝ)
    (G : Fin 0 → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    (components q L κ Λ te S 0 μ Φ G (fun _=>0)).coarse=0 := by
  simp [components,weightedNorm,coordinateMaximum,nonempty_Icc.mpr hS]

/-- Numerical form used by the unweighted three-row system. This only
uses ordinary provisional component caps, with the actual inherited entry. -/
theorem system_payment {E E₀ U Y P X b c p V K e s₀ S hStar : ℝ}
    (hS : 0 ≤ S) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hV : 0 ≤ V)
    (hh : 0 ≤ hStar) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (hE : E ≤ Y) (hU : U ≤ hStar)
    (hRow : E ≤ E₀+S*(b*E+c*p^3*(U+Y+P+p*X)+8*p^2*X+V)+K*e*(1+s₀)^2*(1+S)^3) :
    E ≤ E₀+(1+S)*(b+c*p^3+8*p^2)*(hStar+Y+P+X)+
      (V+K*e*(1+s₀)^2)*(1+S)^3 := by
  let Q := hStar+Y+P+X
  have hQ : 0 ≤ Q := by dsimp only [Q];positivity
  have hEY : E ≤ Q := hE.trans (by dsimp only [Q];linarith only [hh,hP,hX])
  have hXY : X ≤ Q := by dsimp only [Q];linarith only [hh,hY,hP]
  have hF : U+Y+P+p*X ≤ Q := by
    have h := mul_le_of_le_one_left hX hp₁
    dsimp only [Q]
    linarith only [hU,h]
  have hTerms : b*E+c*p^3*(U+Y+P+p*X)+8*p^2*X ≤ (b+c*p^3+8*p^2)*Q := by
    have h₁ := mul_le_mul_of_nonneg_left hEY hb
    have h₂ := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ c*p^3)
    have h₃ := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 8*p^2)
    nlinarith only [h₁,h₂,h₃]
  have hFeed : S*(b*E+c*p^3*(U+Y+P+p*X)+8*p^2*X) ≤ (1+S)*(b+c*p^3+8*p^2)*Q :=
    (mul_le_mul_of_nonneg_left hTerms hS).trans (by
      have h := mul_le_mul_of_nonneg_right (show S ≤ 1+S by linarith) (by positivity : 0 ≤ (b+c*p^3+8*p^2)*Q)
      nlinarith only [h])
  have hTime : S ≤ (1+S)^3 := by nlinarith [sq_nonneg S,mul_nonneg hS (sq_nonneg S)]
  have hSource := mul_le_mul_of_nonneg_left hTime hV
  dsimp only [Q] at hFeed
  nlinarith only [hRow,hFeed,hSource]


/-- Apply the genuine original-history supplier once, retaining its entire output first. -/
theorem on_original_histories {q δ rn ap CQ K Cgeo M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc
    Ccentral Cqs Cqp Clinear Cfine τStar : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/32)
    (hap : 0 < ap) (hCQ : 1 ≤ CQ) (hK : 16 ≤ K) (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hy : 0 ≤ Cy)
    (hMean : 0 ≤ CpMean) (hSh : 0 ≤ Csh) (hPh : 0 ≤ Cph) (hAct : 0 ≤ Caction) (hPatch : 0 ≤ Cpatch)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) (hCent : 0 ≤ Ccentral) (hqs : 0 ≤ Cqs) (hqp : 0 ≤ Cqp)
    (hLinear : 0 ≤ Clinear) (hFineC : 0 ≤ Cfine) (hStar : 0 < τStar) :
    ∃ A ≥ (1:ℝ), ∀ Csched ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {B ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    n < N → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (QuietHierarchyInitialCarrier.tag eQ p) →
    ∀ (ψ : ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let f := time te (tau q L n)
    (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) →
    GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8) M Cg τStar J CpMean Cchart Cpatch Cproj Cy CphaseLower Ccompare
      (by norm_num) (fun _=>N) strength Ω μ n G →
    ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G →
    GraphSlopeData q L T (1/4) Λ (1/2) τStar Cg Cy (fun _=>N) μ n Φ G →
    ClosedParameterData q L T n μ Φ →
    PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G →
    CurrentGradientPaidSlopeData Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine Csh Cph Caction Cpatch Cy M Cg q L T (1/4) Λ τStar n N Ω μ Φ G →
    FineConfigurationData Cc q L T n μ Φ →
    ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T) →
    (∀ s ∈ Ioo (0:ℝ) S, (∑ i : Fin 4,variance (μ 1 n i (f s))) ≤ 8*CQ*(a q L n)^2) →
    ActivatedCoverage q L δ Cgeo K te (f S) N n (Ω 1) (μ 1) →
    (∀ s ∈ Ioo (0:ℝ) S, PresectionReceiverTail.OutgoingAt q L δ Cgeo K (f s) N n (Ω 1) (μ 1)) →
    let gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
    let E := fun s => coordinateMaximum q L (1/4) Λ μ n Φ G (f s)
    let tail := fun s => A*epsilon q L n*(1+te/tau q L n+s)^2
    let P := fun s => ActualCoarseLateMaximum.price q L M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear
      Cfine CQ (eventConstant (2*CQ)) Cg (1/2) gap n (E s) ‖actualDifference q L te n μ Φ s‖ ‖actualImpulse q L te n μ Φ s‖ (tail s)
    (ContinuousOn E (Icc 0 S) ∧ ContinuousOn P (Icc 0 S) ∧ IntegrableOn P (Icc 0 S) ∧
    (∀ s ∈ Ioo (0:ℝ) S,∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,(E (s+v)-E s)/v ≤ P s+ε) ∧
    ∀ a ∈ Icc (0:ℝ) S, ∀ b ∈ Icc a S, IntervalIntegrable P volume a b ∧ E b ≤ E a+∫ z in a..b,P z) ∧
    let v := components q L (1/4) Λ te S n μ Φ G (fun _=>0)
    let Y : NNReal := v.action+v.stable+v.coarse
    let α := positionRatio q L n
    let b := ActualCoarsePreliminaryMaximum.feedback M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cg (1/2)*
      (tau q L n/tau q L (n-1)+tau q L n*h L^beta q)
    let cf := configurationCoefficient Cg Cfine Cc (eventConstant (2*CQ)) Cs Cp Caction Cpatch Cg
    let cv := varianceCoefficient Cg gap Cs Cp Caction Cpatch Cg*CQ*(eta q L n)^2
    let ct := tailCoefficient Cg Cs Cp Caction Cpatch Cg
    let entry := coordinateMaximum q L (1/4) Λ μ n Φ G te
    ((v.coarse:ℝ) ≤ entry+S*(b*v.coarse+cf*α^3*((v.expanding:ℝ)+Y+v.angle+α*v.impulse)+8*α^2*v.impulse+cv)+
      ct*(A*epsilon q L n)*(1+te/tau q L n)^2*(1+S)^3) ∧
    (∀ hStar ≥ (0:ℝ),(v.expanding:ℝ) ≤ hStar →
      (v.coarse:ℝ) ≤ entry+(1+S)*(b+cf*α^3+8*α^2)*(hStar+Y+v.angle+v.impulse)+
        (cv+ct*(A*epsilon q L n)*(1+te/tau q L n)^2)*(1+S)^3) ∧
    (n=0 → v.coarse=0) := by
  obtain ⟨A,hA,hFamily⟩ := OriginalCoarseLaterRows.on_original_histories
    hq hδ hδmax hrn hrnmax hap hCQ hK hM hCg hy hMean hSh hPh hAct hPatch hCs hCp hCc hCent hqs hqp hLinear hFineC hStar
  refine ⟨A,hA,?_⟩
  intro Csched hSched
  filter_upwards [hFamily Csched hSched] with L hFamilyL
  intro B ε η₀ T te S Λ Cproj Ccompare CphaseLower Cchart J N n hq₀ degrees hNum hn hT₀ hT hte hS hEnd hSchedT
    p u eQ eT hQ hTag hOffset ψ Φ G
  dsimp only
  intro hRows hGr hActual hGSl hClosed hPaid hSlope hFine hCoarse hVar hCover hAdj
  have hOld := hFamilyL degrees hNum hn hT₀ hT hte hS hEnd hSchedT p u eQ eT hQ hTag hOffset ψ Φ G
    hRows hGr hActual hGSl hClosed hPaid hSlope hFine hCoarse hVar hCover hAdj
  refine ⟨hOld,?_⟩
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let α := positionRatio q L n
  let gap := HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3
  let b := ActualCoarsePreliminaryMaximum.feedback M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cg (1/2)*
    (τ/tau q L (n-1)+τ*h L^beta q)
  let cf := configurationCoefficient Cg Cfine Cc (eventConstant (2*CQ)) Cs Cp Caction Cpatch Cg
  let cv := varianceCoefficient Cg gap Cs Cp Caction Cpatch Cg*CQ*(eta q L n)^2
  let ct := tailCoefficient Cg Cs Cp Caction Cpatch Cg
  let v := components q L (1/4) Λ te S n μ Φ G (fun _=>0)
  let Y : NNReal := v.action+v.stable+v.coarse
  let E := fun s=>coordinateMaximum q L (1/4) Λ μ n Φ G (time te τ s)
  let D := actualDifference q L te n μ Φ
  let price := fun s=>b*E s+cf*α^3*‖D s‖+8*α^2*‖α⁻¹ • (D s).2.2‖+cv+ct*((A*epsilon q L n)*(1+te/τ+s)^2)
  have hτ := tau_pos q L n
  have hEvt : 0 ≤ eventConstant (2*CQ) := zero_le_one.trans (le_max_left _ _)
  have hAbs : 0 ≤ ActualCoarsePatchFeedback.absoluteConstant := by
    unfold ActualCoarsePatchFeedback.absoluteConstant HierarchyCentroidAverage.hessianConstant;positivity
  have hB : 0 ≤ ActualCoarsePreliminaryMaximum.feedback M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cg (1/2) := by
    unfold ActualCoarsePreliminaryMaximum.feedback ActualCoarseAlignedCenterPreliminaryPayment.feedback
      ActualCoarseCombinedPayment.rowFeedback ActualCoarsePatchFeedback.feedbackCoefficient ActualCoarseGraphPayment.feedback
    positivity
  have hb : 0 ≤ b := mul_nonneg hB (add_nonneg
    (div_nonneg hτ.le (tau_pos q L (n-1)).le) (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)))
  have hcf : 0 ≤ cf := by dsimp only [cf,configurationCoefficient];positivity
  have hcv : 0 ≤ cv := by
    dsimp only [cv,varianceCoefficient,gap,HierarchyCentroidAverage.hessianConstant]
    positivity
  have hct : 0 ≤ ct := by dsimp only [ct,tailCoefficient];positivity
  have he : 0 ≤ A*epsilon q L n := mul_nonneg (zero_le_one.trans hA) (epsilon_pos (L_pos_of_log_eight_le hNum.1) q n).le
  have hEqPrice : (fun s=>ActualCoarseLateMaximum.price q L M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear
      Cfine CQ (eventConstant (2*CQ)) Cg (1/2) gap n (E s) ‖D s‖ ‖actualImpulse q L te n μ Φ s‖
      (A*epsilon q L n*(1+te/τ+s)^2))=price := by
    funext s
    exact price_eq q L M Cg Cy CpMean Csh Cph Caction Cpatch Cs Cp Cc Ccentral Cqs Cqp Clinear Cfine CQ (eventConstant (2*CQ)) Cg (1/2) gap n
      (E s) ‖D s‖ ‖actualImpulse q L te n μ Φ s‖ (A*epsilon q L n*(1+te/τ+s)^2)
  have hPC : ContinuousOn price (Icc 0 S) := by
    rw [←hEqPrice]
    exact hOld.2.1
  have hRow : ∀ s ∈ Icc (0:ℝ) S,E s ≤ E 0+∫ z in 0..s,price z := by
    intro s hs
    rw [←hEqPrice]
    exact (hOld.2.2.2.2 0 ⟨le_rfl,hS⟩ s hs).2
  have hCap := material_maximum hte hS hEnd hb hcf hcv hct he (div_nonneg hte hτ.le) μ Φ G hClosed hCoarse hPC hRow
  have hα₁ : α ≤ 1 := (positionRatio_le_one_eighth hq hNum.1 n).trans (by norm_num)
  refine ⟨?_,?_,?_⟩
  · simpa only [time,mul_zero,add_zero] using hCap
  · intro hStar hh hU
    have hEY : (v.coarse:ℝ) ≤ Y := by
      dsimp only [Y]
      simp only [NNReal.coe_add]
      exact le_add_of_nonneg_left (add_nonneg v.action.coe_nonneg v.stable.coe_nonneg)
    have h := system_payment hS hb hcf (positionRatio_pos q L n).le hα₁ hcv hh Y.coe_nonneg v.angle.coe_nonneg v.impulse.coe_nonneg hEY hU hCap
    simpa only [time,mul_zero,add_zero] using h
  · intro hz
    subst n
    exact zero_coarse q L (1/4) Λ te S hS μ Φ G

/-- Every fixed polynomial horizon loss is paid uniformly before all
indices. The outer coefficient is the literal preceding-clock ratio. -/
theorem coefficient_margin {q B C Cs tol : ℝ} (hq : 3 ≤ q)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (htol : 0 < tol) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → ∀ S : ℝ, 0 ≤ S → S ≤ Cs*(1+ell q L n) →
      (1+S)^m*(B*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q)+
        C*(positionRatio q L n)^3+8*(positionRatio q L n)^2) ≤ tol := by
  let D := (1+Cs)^m*(1+B+C+8)
  have hD : 0 < D := by dsimp only [D];positivity
  have ht : 0 < tol/(2*D) := div_pos htol (by positivity)
  filter_upwards [Scales.ReceiverComparisonMargins.comparison hq ht m,
    Scales.ReceiverComparisonMargins.adjacent hq ht m,eventually_ge_atTop (Real.log 8)] with L hPay hOut hL
  intro n hn S hS hH
  let p := positionRatio q L n
  let A := tau q L n*h L^beta q
  let r := tau q L n/tau q L (n-1)
  let W := ReferenceBox.width q L n+p^2
  have hp : 0 ≤ p := (positionRatio_pos q L n).le
  have hp₁ : p ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hr : 0 ≤ r := div_nonneg (tau_pos q L n).le (tau_pos q L (n-1)).le
  have hAw : A ≤ ReferenceBox.width q L n := le_add_of_nonneg_right (sq_nonneg _)
  have hw : 0 ≤ W := add_nonneg (hA.trans hAw) (sq_nonneg p)
  have hP3 : p^3 ≤ p^2 := by nlinarith only [mul_le_of_le_one_right (sq_nonneg p) hp₁]
  have hInner : B*(r+A)+C*p^3+8*p^2 ≤ (1+B+C+8)*(r+W) := by
    have h₁ := mul_le_mul_of_nonneg_left (show r+A ≤ r+W by dsimp only [W];nlinarith only [hAw,sq_nonneg p]) hB
    have h₂ := mul_le_mul_of_nonneg_left (hP3.trans (show p^2 ≤ r+W by dsimp only [W];linarith only [hr,hA.trans hAw])) hC
    have h₃ := mul_le_mul_of_nonneg_left (show p^2 ≤ r+W by dsimp only [W];linarith only [hr,hA.trans hAw]) (by norm_num : (0:ℝ)≤8)
    nlinarith only [h₁,h₂,h₃,add_nonneg hr hw]
  have hEll : 0 ≤ ell q L n := ell_nonneg hq hL n
  have hHorizon : (1+S)^m ≤ (1+Cs)^m*(1+ell q L n)^m := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hS]) (by nlinarith only [hH,hEll,hCs]) m
  have hMajor := mul_le_mul hHorizon hInner (by positivity : 0 ≤ B*(r+A)+C*p^3+8*p^2) (by positivity : 0 ≤ (1+Cs)^m*(1+ell q L n)^m)
  have hMajor' : (1+S)^m*(B*(r+A)+C*p^3+8*p^2) ≤ D*((1+ell q L n)^m*(r+W)) :=
    hMajor.trans_eq (by dsimp only [D];ring)
  have he := (epsilon_pos (L_pos_of_log_eight_le hL) q n)
  have hVariance : 0 ≤ (eta q L n)^2/epsilon q L n := div_nonneg (sq_nonneg _) he.le
  have hPay' : (1+ell q L n)^m*W ≤ tol/(2*D) := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hVariance) (pow_nonneg (by linarith only [hEll]) m)).trans (hPay n)
  have hPred : n-1+1=n := by omega
  have hOut' : (1+ell q L n)^m*r ≤ tol/(2*D) := by
    simpa only [Scales.timeRatio,hPred] using hOut (n-1) n (by omega)
  have hPaid := mul_le_mul_of_nonneg_left (add_le_add hOut' hPay') hD.le
  rw [←mul_add] at hPaid
  have hPaid' : D*((1+ell q L n)^m*(r+W)) ≤ tol := by
    have hR : D*(tol/(2*D)+tol/(2*D))=tol := by field_simp;ring
    exact hPaid.trans_eq hR
  exact hMajor'.trans hPaid'

end EulerLean.Patch.OriginalCoarseUnweightedCaps
