import EulerLean.Patch.PresectionFineUpperColumns
import EulerLean.Patch.ReceiverImpulseNumericalPrice

/-! Printed pp. 52–57. After the adjacent section the absolute upper
shape and phase terms are controlled by the actual outgoing donors
at the full physical age of the receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOutgoingUpperColumns
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedNeutralUpperC1 ActivatedLargerObserverTailBounds
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1 SelectedFineUpperOffsetAffineHelper SelectedFineTriangularWeightedRemainderHelper
open SelectedFinePhaseComparisonHelper WeightedWienerSpace MatchedOutgoingNeutralEnvelopes ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The fixed quadratic majorant retains the absolute age of the two
original signed impulses. -/
theorem forcing_polynomial (Cgeo K : ℝ) (hK : 16 ≤ K) :
    ∃ D ≥ (1:ℝ), ∀ z ≥ (0:ℝ), ActualCoarseUpperPhaseIntegral.forcing Cgeo K z ≤ D*(1+z)^2 := by
  let I := 32*(impulseCoefficient Cgeo K+impulseConstant)
  let V := 192*costCoefficient Cgeo K
  let Q := 192*costConstant
  obtain ⟨hV,hI,_,_⟩ := coefficients (Cgeometry:=Cgeo) hK
  have hi : 0 ≤ I := by dsimp only [I,impulseConstant]; positivity
  have hv : 0 ≤ V := mul_nonneg (by norm_num) hV
  have hq : 0 ≤ Q := by norm_num [Q,costConstant]
  refine ⟨1+I+V+Q,by linarith,?_⟩
  intro z hz
  have h₁ : z+z^2 ≤ (1+z)^2 := by nlinarith only [hz]
  have h₂ : 1+z ≤ (1+z)^2 := by nlinarith only [hz,sq_nonneg z]
  have h₃ : 1 ≤ (1+z)^2 := by nlinarith only [hz,sq_nonneg z]
  change I*(z+z^2)+V*(1+z)+Q ≤ (1+I+V+Q)*(1+z)^2
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hi,mul_le_mul_of_nonneg_left h₂ hv,
    mul_le_mul_of_nonneg_left h₃ hq,sq_nonneg (1+z)]

/-- The upper residuals in the actual fine equations and the two
material tail weights obey one quadratic bound. Each donor is sampled
on its own outgoing section at the receiver's physical time. -/
theorem on_original_history {Cgeo K : ℝ} (hK : 16 ≤ K) :
    ∃ A ≥ (1:ℝ), ∀ {q L B δ rn CQ T Ttail te s Cf Ccentral Cqs Cs Cqp Cph Ccompare Cevt Cscaled Cy κ Λ τStar r : ℝ}
      {N n : ℕ} {hq₀ : 1 < q}, 3 ≤ q → Real.log 8 ≤ L → 0 < δ → δ ≤ 1/64 →
    n+1 ≤ N → 2*d q L n ≤ δ*R L n → 0 ≤ te → T ≤ 1 → Ttail ≤ T → 0 ≤ s →
    let τ := tau q L n
    let t := time te τ s
    t ∈ Ioo (0:ℝ) T → t ≤ Ttail →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT → ∀ ψ,
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
    NeutralData q L N (μ 0) →
    (∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (Z 1 t+(R L j:Plane)) (δ*R L j) → μ 1 j i t x=0) →
    ActivatedCoverage q L δ Cgeo K te Ttail N n (Ω 1) (μ 1) →
    PresectionReceiverTail.OutgoingAt q L δ Cgeo K t N n (Ω 1) (μ 1) →
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    (∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*CQ*(a q L n)^2 →
    0 < Cf → ShapeJacobianBounds Cf → 0 ≤ Cqs → 0 ≤ Cqp → CoarseInternalQuadraticCapability Ccentral Cqs Cqp →
    ActualParameterJetsData q L T n N Ω μ Φ →
    ScaledQueryData q L 0 (T/τ) Cscaled Cevt n μ (Φ (Fin.last n)) →
    ActualLowerShapeData q L T κ Λ τStar Cy Cs μ n Φ G →
    ActualCoordinateData q L T κ Λ τStar Cy Cph Ccompare μ n Φ G →
    ActualFinePatchSizeData q L r t n Ω μ → (∀ j : Fin n, t/tau q L j ≤ τStar) →
    let P := (A*epsilon q L n)*(1+te/τ+s)^2
    FineUpperOffsetData q L δ n (fun _=>N) μ t (fun h=>Z h t) (Φ (Fin.last n)) ∧
    tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ P ∧
    ‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖+
      |(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2| ≤ P := by
  obtain ⟨D,hD,hForce⟩ := forcing_polynomial Cgeo K hK
  obtain ⟨Us,hUs,Up,hUp,hBoth⟩ := SelectedFineOwnUpperRemainder.same_selected_upper_remainder_at
  let A := (1+Us+Up)*D
  have hD₀ := zero_le_one.trans hD
  have hDle : D ≤ A := le_mul_of_one_le_left hD₀ (by linarith only [hUs,hUp])
  refine ⟨A,hD.trans hDle,?_⟩
  intro q L B δ rn CQ T Ttail te s Cf Ccentral Cqs Cs Cqp Cph Ccompare Cevt Cscaled Cy κ Λ τStar r N n hq₀
    hq hL hδ hδmax hn hSize hte hT hEndTail hs
  dsimp only
  intro ht htTail p u eQ eT hQuiet hTag ψ
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L n
  let t := time te τ s
  let τ₀ := tau_pos q L n
  let nf : Fin (N+1) := ⟨n,by omega⟩
  intro hNeutral hMacro hCover hAdj Φ G hRow hVar hf hJac hqs hqp hStatic hJets hScaled hLower hActual hPatch hClock
  have htT : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT⟩
  have hteT : t ∈ Icc te Ttail := ⟨le_add_of_nonneg_right (mul_nonneg τ₀.le hs),htTail⟩
  have hUpper := OriginalReceiverUpperTaylor.at_time hL hδ.le hδmax ((Nat.le_succ n).trans hn)
    hSize hT htT p (u 0) eQ eT hQuiet hTag ψ (Φ (Fin.last n)) hMacro hRow
  have hp (h : Fin 2) := (hRow t htT h).2
  have hL₀ := (L_pos_of_log_eight_le hL).le
  obtain ⟨_,_,_,_,_,_,hS⟩ := weighted_remainder_at hf hJac hqs hL₀ hStatic ((Nat.le_succ n).trans hn)
    Ω μ Φ G hJets hScaled hLower hPatch ht (rfl : time te τ s=t) hClock hp
  obtain ⟨_,_,_,_,_,_,hP⟩ := fine_phase_comparison_at hqp hL₀ hStatic ((Nat.le_succ n).trans hn)
    Ω μ Φ G hJets hScaled hLower hActual hPatch ht (rfl : time te τ s=t) hClock hp
  have hQuery := hBoth q L B δ rn CQ Cf Cqs Cs Cqp Cph Cevt Cy κ Λ N hq₀ eQ p u eT hQuiet ψ
    nf t ht1 hVar Φ G hf.le hS hP hUpper (fun h => ⟨(hp h).1,(hp h).2.1⟩)
  let b := tailWeight q L t N n (μ 1)+tailWeight q L t N n (μ 0)
  have hMean (bs : Fin 4 → Plane) : SourceRigidResidual.mean bs=Vortex.centroid (bs 0) (bs 1) (bs 2) (bs 3) := rfl
  have hSprice : ‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖ ≤ Us*b := by
    simpa only [nf,μ,Ω,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide,ReceiverFineResidualPrice.shapeTerms,
      b,tailWeight,impulse,groupedCost,hMean] using hQuery.2.2.2.2.1
  have hPprice : |(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2| ≤ Up*b := by
    simpa only [nf,μ,Ω,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide,ReceiverFineResidualPrice.phaseTerms,
      b,tailWeight,impulse,groupedCost,hMean] using hQuery.2.2.2.2.2.1
  have hTail := ReceiverImpulseNumericalPrice.original_tail_all hq hL hK hn hte (hEndTail.trans hT) hteT p (u 0) eQ hTag ψ hNeutral hCover hAdj
  have hAge : t/τ=te/τ+s := by
    change (te+τ*s)/τ=te/τ+s
    rw [add_div,show τ*s/τ=s from (div_eq_iff τ₀.ne').2 (mul_comm τ s)]
  let e := epsilon q L n*(1+te/τ+s)^2
  have heps := (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have he : 0 ≤ e := mul_nonneg heps (sq_nonneg _)
  have hPaid : b ≤ D*e := by
    unfold b
    rw [add_comm]
    apply hTail.trans
    have z := hForce (t/τ) (div_nonneg htT.1 τ₀.le)
    rw [hAge] at z ⊢
    dsimp only [e]
    nlinarith only [mul_le_mul_of_nonneg_left z heps,show 1+(te/τ+s)=1+te/τ+s by ring]
  refine ⟨hUpper,?_,?_⟩
  · rw [add_comm]
    exact hPaid.trans ((mul_le_mul_of_nonneg_right hDle he).trans_eq (by dsimp only [e]; ring))
  · apply (add_le_add hSprice hPprice).trans
    change Us*b+Up*b ≤ A*epsilon q L n*(1+te/τ+s)^2
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left hPaid hUs.le,mul_le_mul_of_nonneg_left hPaid hUp.le,
      mul_nonneg hD₀ he,show e=epsilon q L n*(1+te/τ+s)^2 from rfl]

end EulerLean.Patch.OriginalOutgoingUpperColumns
