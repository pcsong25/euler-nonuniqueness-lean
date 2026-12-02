import EulerLean.Patch.OriginalReceiverUpperTaylor
import EulerLean.Patch.PresectionDonorCoverage
import EulerLean.Patch.PresectionUpperForcing
import EulerLean.Patch.SelectedFineOwnUpperRemainderC1
import EulerLean.Patch.ReceiverFineResidualPrice

/-! The unsigned prices of the two upper projections before the
outgoing section on printed p. 55 use the compact adjacent donor and
each deeper donor's fixed original history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionFineUpperColumns
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedNeutralUpperC1 ActivatedLargerObserverTailBounds
open SelectedFineUpperOffsetAffineHelper SelectedFineTriangularWeightedRemainderHelper
open SelectedFinePhaseComparisonHelper WeightedWienerSpace
open PresectionReceiverTail PresectionDonorCoverage PresectionComparisonClock
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- A fixed constant bounds the actual two upper residual columns and
the two tail weights. The same material Taylor data are retained for
the scaled impulse comparison on every time in the preliminary window. -/
theorem exists_bound {K Cgeo : ℝ} (hK : 16 ≤ K) (hC : 0 ≤ Cgeo) :
    ∃ A ≥ (1:ℝ), ∀ {q L B δ rn CQ CU CP T te t Cf Cqs Cs Cqp Cph Cevt Cy κ Λ : ℝ}
      {N n : ℕ} {hq₀ : 1 < q},
    3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 →
    n+1 ≤ N → 2*d q L n ≤ δ*R L n → te ≤ T → T ≤ 1 → t ∈ Icc (0:ℝ) te → t/tau q L n ≤ 1 →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT → ∀ ψ,
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
    NeutralData q L N (μ 0) → UpperData q L δ CU CP N (μ 0) →
    (∀ w ∈ Icc (0:ℝ) te, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z 1 w+(R L j:Plane)) (δ*R L j) → μ 1 j i w x=0) →
    CompactThrough q L Cgeo te (n+1) (μ 1) →
    (∀ m, n+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Cgeo K te N m (Ω 1) (μ 1)) →
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    ActualReceiverCenteredPaths.ChartRows q L T n μ (Φ (Fin.last n)) →
    (∑ i : Fin 4, variance (μ 1 n i t)) ≤ 8*CQ*(a q L n)^2 → 0 ≤ Cf →
    FineWeightedRemainderData Cf Cqs Cs Cevt Cy q L κ Λ t n N Ω μ Φ G →
    FinePhaseRemainderData Cqp Cph Cevt Cy q L κ Λ t n N Ω μ Φ G →
    let P := A*epsilon q L n*source q L n (t/tau q L n)
    FineUpperOffsetData q L δ n (fun _ => N) μ t (fun h => Z h t) (Φ (Fin.last n)) ∧
    tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤ P ∧
    ‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖+
      |(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2| ≤ P := by
  obtain ⟨A,hA,hForcing⟩ := PresectionUpperForcing.exists_bound hK hC
  obtain ⟨Us,hUs,Up,hUp,hBoth⟩ := SelectedFineOwnUpperRemainder.same_selected_upper_remainder_at
  let Bnd := (1+Us+Up)*A
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hBA : A ≤ Bnd := by
    dsimp only [Bnd]
    exact le_mul_of_one_le_left hA₀ (by linarith only [hUs,hUp])
  refine ⟨Bnd,hA.trans hBA,?_⟩
  intro q L B δ rn CQ CU CP T te t Cf Cqs Cs Cqp Cph Cevt Cy κ Λ N n hq₀
    hq hL hScale hδ hδmax hn hSize hEnd hT ht hShort p u eQ eT hQuiet hTag ψ
  dsimp only
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h)
  let nf : Fin (N+1) := ⟨n,Nat.lt_succ_of_le ((Nat.le_succ n).trans hn)⟩
  intro hN hU hMacro hAdj hDeep Φ G hRow hVar hf hS hP
  have htT : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hEnd⟩
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,htT.2.trans hT⟩
  have hUpper := OriginalReceiverUpperTaylor.at_time hL hδ.le hδmax ((Nat.le_succ n).trans hn)
    hSize hT htT p (u 0) eQ eT hQuiet hTag ψ (Φ (Fin.last n)) (hMacro t ht) hRow
  have hTails : tailWeight q L t N n (μ 0)+tailWeight q L t N n (μ 1) ≤
      A*epsilon q L n*source q L n (t/tau q L n) :=
    (hForcing hq hL hScale hδ hδmax ht1 hShort hn p (u 0) eQ hTag ψ (Z 1) hN hU
      (fun w hw => hMacro w ⟨hw.1,hw.2.trans ht.2⟩) (shorter hAdj ht.2)
      (fun m hm hN' => query (hDeep m hm hN') ht)).1
  have hQuery := hBoth q L B δ rn CQ Cf Cqs Cs Cqp Cph Cevt Cy κ Λ N hq₀ eQ p u eT hQuiet ψ
    nf t ht1 hVar Φ G hf hS hP hUpper (fun h => ⟨(hRow t htT h).2.1,(hRow t htT h).2.2.1⟩)
  let b := tailWeight q L t N n (μ 1)+tailWeight q L t N n (μ 0)
  have hMean (bs : Fin 4 → Plane) : SourceRigidResidual.mean bs=Vortex.centroid (bs 0) (bs 1) (bs 2) (bs 3) := rfl
  have hSprice : ‖(ReceiverFineResidualPrice.shapeTerms q L t n N Ω μ Φ).2‖ ≤ Us*b := by
    simpa only [nf,μ,Ω,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide,ReceiverFineResidualPrice.shapeTerms,
      b,tailWeight,impulse,groupedCost,hMean] using hQuery.2.2.2.2.1
  have hPprice : |(ReceiverFineResidualPrice.phaseTerms q L t n N Ω μ Φ).2| ≤ Up*b := by
    simpa only [nf,μ,Ω,ite_true,ite_false,show ¬(1:Fin 2)=0 by decide,ReceiverFineResidualPrice.phaseTerms,
      b,tailWeight,impulse,groupedCost,hMean] using hQuery.2.2.2.2.2.1
  let e := epsilon q L n*source q L n (t/tau q L n)
  have he : 0 ≤ e := mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
    (add_nonneg (timeRatio_pos q L n).le (mul_nonneg (deep_nonneg q L n)
      (add_nonneg zero_le_one (div_nonneg ht.1 (tau_pos q L n).le))))
  have hb : b ≤ A*e := by
    dsimp only [b]
    rw [add_comm]
    exact hTails.trans_eq (mul_assoc _ _ _)
  refine ⟨hUpper,hTails.trans (by simpa only [e,←mul_assoc] using mul_le_mul_of_nonneg_right hBA he),?_⟩
  apply (add_le_add hSprice hPprice).trans
  change Us*b+Up*b ≤ (1+Us+Up)*A*epsilon q L n*source q L n (t/tau q L n)
  rw [mul_assoc ((1+Us+Up)*A)]
  change Us*b+Up*b ≤ (1+Us+Up)*A*e
  nlinarith only [mul_le_mul_of_nonneg_left hb hUs.le,mul_le_mul_of_nonneg_left hb hUp.le,mul_nonneg hA₀ he]

end EulerLean.Patch.PresectionFineUpperColumns
