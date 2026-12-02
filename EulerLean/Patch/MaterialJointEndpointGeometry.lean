import EulerLean.Patch.MaterialCurrentConcentration
import EulerLean.Patch.OriginalLowerShortClockConcentration

/-! Simultaneous strict physical geometry at the currently tested
endpoint, on the initial-history clock for inactive larger clusters
and the actual event clock for the expanding receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialJointEndpointGeometry
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 ReceiverShootingPhaseInterval MaterialReceiverSectionPhase
open CorrectedEnergyStatic ClusterCorrectedTransport OriginalReceiverStoppedCharts SelectedMaterialSignedGrowth
open HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)
open CurrentWeightedDifferenceIntegral WeightedWienerSpace
open scoped ENNReal Topology

/-- Weak simultaneous physical guards and the original signed equation
improve every current or lower geometric face at this endpoint. The
ordinary expanding guard includes the target itself, allowing evaluation
at the actual first positive level. -/
theorem eventually_strict {q B K a₀ C₀ CQ δ rn ap c Cfr hStar sEnt A Cboot Csched : ℝ}
    (u : ℝ → VortexState) (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hCQ : 1 ≤ CQ) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ ap/64)
    (hapmax : ap ≤ 1/2) (hc : c ≤ ap/4) (hh : 0 < hStar) (hhmax : hStar ≤ 1/32) (he : 0 < sEnt)
    (hA : 0 ≤ A) (hBoot : A ≤ Cboot) (hSched : 0 ≤ Csched) :
    ∀ᶠ L : ℝ in atTop, ∀ {ε η₀ te S Λ θ ζ Cz Mr ent tol : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ degrees : Finset ℕ, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    AuxiliaryData q L sEnt u → 0 ≤ te → 0 ≤ S → ∀ n : Fin (N+1), (n:ℕ)<N →
    let T := te+tau q L n*S
    0<T → T≤1 → T ≤ Csched*(∑ j ∈ Finset.Icc (n:ℕ) N,tau q L j*(1+ell q L j)) →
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
    let macroR := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let var := fun j t=>∑ i : Fin 4,variance (μ 1 j i t)
    let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last (n:ℕ)))
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,macroR j t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ (n:ℕ),axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ (n:ℕ),core j t ≤ d q L j*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ (n:ℕ),var j t ≤ 8*CQ*(Scales.a q L j)^2) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,(n:ℕ)<j → ∀ i l : Fin 4,l≠i → (ap/2)*d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,(n:ℕ)<j → core j t ≤ d q L j*(ap/64)) →
    (∃ x ∈ Icc psiMinus psiPlus,∃ m : ℤ,relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi) →
    Prefix q L Λ te S θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G →
    (∀ s ∈ Icc (0:ℝ) S, |D s| ≤ hStar) →
    CurrentConcentrationData q L δ rn c CQ Cfr hStar sEnt te S n Ω μ ∧
    ∀ j : Fin (N+1), (j:ℕ) ≤ n → core j T < d q L j*(rn/2) ∧ macroR j T < δ*R L j ∧
      var j T < 8*CQ*(Scales.a q L j)^2 ∧ axes q L j (μ 1) T ∈ interior SourceQuietChartClosure.sourceBox := by
  have hrn₁ : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  filter_upwards [MaterialCurrentConcentration.eventually_on_original (B:=B) (Cfr:=Cfr) (c:=c) u hq ha₀ hC₀ hSource
    hCQ hδ hδmax hrn hrn₁ hh he.le hA hBoot hSched,
    OriginalLowerShortClockConcentration.eventually_on_original_family (B:=B) (Cfr:=Cfr) hq hδ hδmax hrn hrnmax hapmax hc hCQ hh he hSched,
    ReferenceBox.eventually_all_small hq (abs_nonneg B) (by norm_num : (0:ℝ)<1/64)] with L hCurr hLow hWidth
  intro ε η₀ te S Λ θ ζ Cz Mr ent tol N hq₀ degrees hNum hAux hte hS n hn
  dsimp only
  intro hT hT₁ hSchedule hEntry hCz hζ htol₀ htol p eQ eT hQ hTag hMatch hConc ψ φQ Φ G
    hMacro hBox hCore hVar hHigher hHighCore hPhase hP hOrd
  let T := te+tau q L n*S
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hTmem : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have hCore₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ (n:ℕ)) :=
    (hCore t ht j hj).trans (mul_le_mul_of_nonneg_left (by linarith only [hrn] : rn/2 ≤ rn) (d_pos q L j).le)
  have hGap := (OriginalFamilyCurrentPairGap.on_original_tags (n:=(n:ℕ)) hδ.le hT₁ hrn hrnmax hapmax hc p (u 0) hTag ψ
    hMacro hBox hCore₁ hHigher hHighCore).2
  have hC := (hCurr degrees hNum hAux hT hT₁ hte hS n hn le_rfl hEntry hCz hζ htol₀ htol p eQ eT hQ hTag hMatch hConc
    ψ φQ Φ G hMacro (fun t ht=>hBox t ht n le_rfl) (fun t ht=>hCore t ht n le_rfl) (fun t ht=>hVar t ht n le_rfl)
    (fun t ht j hj i l hli=>hGap t (Ioo_subset_Icc_self ht) j (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))) i l hli)
    hPhase hP hOrd).2
  have hLower := hLow degrees hNum p u eQ eT hQ hTag hMatch hConc ψ n hn.le hT hT₁ hSchedule hMacro hBox hCore
    (fun t ht j hj=>hVar t ht j hj.le) hHigher hHighCore
  refine ⟨hC,?_⟩
  intro j hj
  rcases lt_or_eq_of_le hj with hlt | heq
  · exact (hLower j hlt).2.2 T hTmem
  have hjn : j=n := Fin.ext heq
  subst j
  have hStrict := (SelectedCurrentStrictGeometry.on_original_tags hδ hrn hCQ hte hS p (u 0) eT hTag ψ n
    (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p) hT₁ hT hC).2.2.2.2 T hTmem
  obtain ⟨_,hCoreS,_,hMacroS,_,hVarS,hAS,hVS,hXS⟩ := hStrict
  refine ⟨hCoreS,hMacroS,hVarS,?_⟩
  have hBoxT := hBox T hTmem n le_rfl
  have hSh := (on_event hq hδ hδmax hrn hrn₁ hCQ hT hT₁ degrees hNum hQ hTag hMatch ψ n hn hte hS le_rfl
    hMacro (fun t ht=>hBox t ht n le_rfl) (fun t ht=>hCore t ht n le_rfl) (fun t ht=>hVar t ht n le_rfl)).2 S ⟨hS,le_rfl⟩
  have hBoxQ : axes q L n (μ 0) T ∈ SourceQuietChartClosure.sourceBox :=
    interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 T ⟨hT.le,hT₁⟩ n).1
  have hu₀ := QuietReceiverRigidChart.parameters_shape (Φ (Fin.last (n:ℕ)) 0) hBoxQ
  have hu₁ := QuietReceiverRigidChart.parameters_shape (Φ (Fin.last (n:ℕ)) 1) hBoxT
  have hDiff := hOrd S ⟨hS,le_rfl⟩
  change |(actualParameters q L (μ 1) n _ T).1.2.1-(actualParameters q L (μ 0) n _ T).1.2.1| ≤ hStar at hDiff
  change (actualParameters q L (μ 1) n _ T).1=ActualReceiverShapeBounds.state q L n (μ 1) T at hu₁
  rw [hu₁,hu₀] at hDiff
  exact SelectedCurrentStrictGeometry.chart_interior_of_expanding_bound (μ 1) (μ 0) hBoxT hAS hVS hXS hSh.1 hDiff
    (by linarith only [hWidth.2 (n:ℕ),hhmax])

end EulerLean.Patch.MaterialJointEndpointGeometry
