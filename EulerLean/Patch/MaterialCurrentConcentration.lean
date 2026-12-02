import EulerLean.Patch.OriginalWeightComparison
import EulerLean.Patch.SelectedMaterialSignedGrowth
import EulerLean.Patch.SelectedCurrentStrictGeometry

/-! The concentration estimate for the original receiving tags, using
the actual signed material equation at the entrance chosen for the
technical constant in the quiet selection. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialCurrentConcentration
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedCurrentWeightedC1
open ReceiverShootingPhaseInterval MaterialReceiverSectionPhase CorrectedEnergyStatic ClusterCorrectedTransport
open HierarchySourceCurrentWeightedDefectC1 (axes)
open QuietHierarchyEulerParameterFamily (Parameters)
open OriginalReceiverStoppedCharts SelectedMaterialSignedGrowth HierarchyQuietSelectedLowerCoordinateC1
open CurrentWeightedDifferenceIntegral SourceSaddleRateDifference SignedCoefficient ReceiverCoefficient WeightedWienerSpace
open scoped Topology ENNReal

/-- On the same physical prefix as the signed equation, recover the
weighted faces at the existing concentration entrance. Therefore the
previously selected concentration constant applies even when the
signed-growth theorem returned a different entrance. -/
theorem eventually_on_original {q B K a₀ C₀ CQ δ rn c Cfr hStar sEnt A Cboot Csched : ℝ}
    (u : ℝ → VortexState) (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hCQ : 1 ≤ CQ) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/16)
    (hhStar : 0 < hStar) (hEnt : 0 ≤ sEnt) (hA : 0 ≤ A) (hBoot : A ≤ Cboot) (hSch : 0 ≤ Csched) :
    ∀ᶠ L : ℝ in atTop, ∀ {ε η₀ T te S Λ θ ζ Cz Mr ent tol : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ degrees : Finset ℕ, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    AuxiliaryData q L sEnt u → 0 < T → T ≤ 1 → 0 ≤ te → 0 ≤ S →
    ∀ n : Fin (N+1), (n:ℕ)<N → te+tau q L n*S ≤ T →
    te ≤ Csched*(∑ j ∈ Finset.Icc ((n:ℕ)+1) N,tau q L j*(1+ell q L j)) →
    1 ≤ Cz → ζ ≤ mStar/(32*Cz) → 0 ≤ tol → tol ≤ mStar/(32*(1+Cboot)) →
    ∀ (p : Parameters q L B N) (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c CQ Cfr hStar sEnt N p u eQ eT →
    ∀ (ψ : ℝ) (φQ : ℝ → ℝ) (Φ : Fin ((n:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (n:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity (Ω 1 z))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last (n:ℕ)))
    let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T,core n t ≤ d q L n*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*CQ*(Scales.a q L n)^2) →
    (∀ t ∈ Ioo (0:ℝ) (te+tau q L n*S),∀ j ∈ (Finset.range (N+1)).erase (n:ℕ),∀ i l : Fin 4,l≠i →
      c*d q L j+2*core j t ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∃ x ∈ Icc psiMinus psiPlus,∃ m : ℤ,relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi) →
    Prefix q L Λ te S θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G →
    (∀ s ∈ Icc (0:ℝ) S, |D s| ≤ hStar) →
    (∀ s ∈ Icc sEnt S, cw*epsilon q L n < weight aR s*D s ∧ weight aR s*D s < CW*epsilon q L n) ∧
    CurrentConcentrationData q L δ rn c CQ Cfr hStar sEnt te S n Ω μ := by
  have hm := ReceiverShootingPhaseInterval.properties.1
  filter_upwards [OriginalWeightComparison.eventually_compare u hq ha₀ hC₀ hSource
    (show 0 ≤ shapeCost CQ from add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg B) hA hSch (div_pos hm (by norm_num : (0:ℝ)<16)),
    SourceComparisonShortClock.eventually_finite_schedule hq hSch zero_lt_one] with L hCompare hClock
  intro ε η₀ T te S Λ θ ζ Cz Mr ent tol N hq₀ degrees hNum hAux hT hT₁ hte hS n hn hEnd hSchedule hCz hζ htol₀ htol
    p eQ eT hQ hTag hMatching hCon ψ φQ Φ G
  dsimp only
  intro hMacro hBox hCore hVar hGap hPhase hP hOrd
  let τ := tau q L n
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let φ := Φ (Fin.last (n:ℕ))
  let D := MaterialReceiverExpandingEquation.difference q L te n μ φ
  let shape := fun h s=>ActualReceiverShapeBounds.state q L n (μ h) (time te τ s)
  let εn := epsilon q L n
  have hε : 0 < εn := epsilon_pos (L_pos_of_log_eight_le hNum.1) q n
  have hτ := tau_pos q L n
  have ht (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : time te τ s ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hDelta (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : D s=(shape 1 s).2.1-(shape 0 s).2.1 := by
    have ht' := ht s hs
    have h₀ := QuietReceiverRigidChart.parameters_shape (φ 0)
      (interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 _ ⟨ht'.1,ht'.2.trans hT₁⟩ n).1)
    have h₁ := QuietReceiverRigidChart.parameters_shape (φ 1) (hBox _ ht')
    change (actualParameters q L (μ 1) n (φ 1) (time te τ s)).1.2.1-
      (actualParameters q L (μ 0) n (φ 0) (time te τ s)).1.2.1=_
    change (actualParameters q L (μ 0) n (φ 0) (time te τ s)).1=shape 0 s at h₀
    rw [h₁,h₀]
  obtain ⟨hSh,hAbs⟩ := on_event hq hδ hδmax hrn hrnmax hCQ hT hT₁ degrees hNum hQ hTag hMatching ψ n hn
    hte hS hEnd hMacro hBox hCore hVar
  obtain ⟨hEU,hAmp,_,_⟩ := hP.2.2.2.2.2.2.2.2.2.2.2 hζ htol
  obtain ⟨x,hx,k,hMod⟩ := hPhase
  let f := actualForcing u (timeRatio q L n) (relative (μ 1) n te θ φQ)
  have hSignal (s : ℝ) (hs : s ∈ Icc sEnt S) :
      3*mStar/4 ≤ ∫ t in 0..s,weight aR t*f t ∧ (∫ t in 0..s,weight aR t*f t) ≤ 1+mStar/4 := by
    let hSub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
    have hApprox := hCompare n N te s x hte (hEnt.trans hs.1) hSchedule (shape 1) (shape 0)
      ((hSh 1).1.mono hSub) ((hSh 0).1.mono hSub) (fun v hv=>(hSh 1).2 (hSub hv)) (fun v hv=>(hSh 0).2 (hSub hv))
      (fun v hv=>(hAbs v (hSub hv)).1) (fun v hv=>(hAbs v (hSub hv)).2)
      (fun v hv=>by rw [←hDelta v (hSub hv)]; exact hAmp v (hSub hv))
    have hRef := ((hAux n).2.2 x hx s hs.1).2.1
    have hH := ReceiverShootingPhaseInterval.properties.2.2.2.2.2.2.2 x hx
    dsimp only [f]
    rw [(at_mod_pi u (timeRatio q L n) _ x k hMod).1]
    change |(∫ t in 0..s,weight aR t*actualForcing u (timeRatio q L n) x t)-_| ≤ mStar/16 at hApprox
    constructor <;> linarith only [(abs_le.mp hApprox).1,(abs_le.mp hApprox).2,(abs_le.mp hRef).1,(abs_le.mp hRef).2,hH.1,hH.2,hm.le]
  let EU := (ReceiverMaterialSupremum.errors εn (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G aR)).1
  have hBud : mStar/16+(Cz*ζ+tol*(1+EU)) ≤ mStar/4 := by
    have hz := (le_div_iff₀ (by positivity : 0 < 32*Cz)).mp hζ
    have hb := hA.trans hBoot
    have he := (le_div_iff₀ (by positivity : 0 < 32*(1+Cboot))).mp htol
    have hEU' : EU ≤ Cboot := hEU.trans hBoot
    nlinarith only [hz,he,hm.le,mul_le_mul_of_nonneg_left hEU' htol₀]
  obtain ⟨hLo,hHi⟩ := StoppedWeightedReceiverCrossing.source_margins hBud
  have hCost := hP.2.2.2.2.2.2.2.2.1
  have hLate := (StoppedWeightedReceiverCrossing.strict_faces hS hε hP.1 hP.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1
    hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.1 hSignal
    (fun s hs=>(div_le_iff₀ hε).mp (hCost s ⟨hEnt.trans hs.1,hs.2⟩)) hEnt hLo hHi).2
  have hPre := (hClock.2.2 n ((n:ℕ)+1) N (Nat.lt_succ_self _) te hte hSchedule).le
  refine ⟨hLate,hCon ψ n hn te S hte hS (hEnd.trans hT₁) hPre
    (fun t ht=>hMacro t ⟨ht.1,ht.2.trans hEnd⟩) (fun t ht=>hBox t ⟨ht.1,ht.2.trans hEnd⟩)
    (fun t ht=>hCore t ⟨ht.1,ht.2.trans hEnd⟩) (fun t ht=>hVar t ⟨ht.1,ht.2.trans hEnd⟩) hGap ?_ ?_ ?_⟩
  · intro s hs _
    change |(shape 1 s).2.1-(shape 0 s).2.1| ≤ 2*hStar
    rw [←hDelta s hs]
    linarith only [hOrd s hs,hhStar.le]
  · intro s hs
    change cw/2*εn ≤ weight aR s*((shape 1 s).2.1-(shape 0 s).2.1) ∧ weight aR s*((shape 1 s).2.1-(shape 0 s).2.1) ≤ 2*CW*εn
    rw [←hDelta s ⟨hEnt.trans hs.1,hs.2⟩]
    obtain ⟨hlo,hhi⟩ := hLate s hs
    have hl := mul_pos coefficient_constants.1 hε
    have hh := mul_pos (coefficient_constants.1.trans coefficient_constants.2) hε
    change cw*εn < weight aR s*D s at hlo
    change weight aR s*D s < CW*εn at hhi
    constructor <;> linarith only [hlo,hhi,hl,hh]
  · intro _
    change (shape 1 S).2.1-(shape 0 S).2.1 ≤ hStar
    rw [←hDelta S ⟨hS,le_rfl⟩]
    exact (le_abs_self (D S)).trans (hOrd S ⟨hS,le_rfl⟩)

end EulerLean.Patch.MaterialCurrentConcentration
