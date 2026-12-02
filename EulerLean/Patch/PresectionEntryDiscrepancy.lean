import EulerLean.Patch.ActualCoarseCoordinateContinuity
import EulerLean.Patch.MaterialReceiverExpandingEquation
import EulerLean.Patch.OriginalFamilyParameterCompatibility

/-! Printed p. 55. The preliminary comparison is anchored at original
physical time zero. At the outgoing time its value is inherited by the
next receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionEntryDiscrepancy
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open CanonicalSpatialRescaling
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyMatchedLowerGradientBoundC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The fine parameter difference, its separately scaled impulse, and
the finite maximum of the coarser centered, chart, and graph differences. -/
def size (q L κ Λ : ℝ) (n : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) (t : ℝ) : ℝ :=
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  ‖p 1-p 0‖+‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖+coordinateMaximum q L κ Λ μ n Φ G t

/-- On any clock the literal expanding difference at an event origin
is bounded by the physical comparison at that time. -/
theorem inherited_component (q L κ Λ te : ℝ) (n : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    |MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) 0| ≤ size q L κ Λ n μ Φ G te := by
  let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) te
  have h := (norm_fst_le (p 1-p 0).1.2).trans ((norm_snd_le (p 1-p 0).1).trans (norm_fst_le (p 1-p 0)))
  change |(p 1).1.2.1-(p 0).1.2.1| ≤ ‖p 1-p 0‖ at h
  have hE : 0 ≤ coordinateMaximum q L κ Λ μ n Φ G te := by unfold coordinateMaximum; positivity
  simp only [MaterialReceiverExpandingEquation.difference,time,mul_zero,add_zero,size]
  exact h.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right hE))

/-- The two disk histories set every fine and coarse discrepancy to zero
at physical time zero. Each graph norm is evaluated using the actual
source-3.4 history and its integral starting from zero. -/
theorem initial {q L B δ T κ Λ J R M C τStar Cphase Cres : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hn : n < N) (hT : 0 ≤ T) (hStar : 0 ≤ τStar) (hκ : 0 < κ)
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hLower : LowerMatchingData q L B N p u eQ eT) (ψ : ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) →
    (∀ (j : Fin n) (i : Fin 4), DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M)
      (C:=C) (τStar:=τStar) hκ (fun _ => N) strength μ j i (G j i)) →
    size q L κ Λ n μ Φ G 0=0 := by
  dsimp only
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  intro hPhase hDonor
  have hm (j : ℕ) (hj : j ≤ n) (i : Fin 4) : μ 1 j i 0=μ 0 j i 0 :=
    (hLower ψ ⟨j,Nat.lt_succ_of_le (hj.trans hn.le)⟩ (hj.trans_lt hn) i).2.2.1
  have hp (j : Fin (n+1)) : actualParameters q L (μ 1) j (Φ j 1) 0=actualParameters q L (μ 0) j (Φ j 0) 0 := by
    have hj : (j:ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hφ (a : Fin 2) : Φ j a 0=0 := (hPhase j a).2.2.2.2.2.2.1
    dsimp only [actualParameters]
    simp only [hm j hj,hφ]
  have hCc (j : Fin n) : HierarchyAlignedPositions.alignedCenterDifference L
      (fun h k i => center (μ h k i 0)) n j=0 := by
    dsimp only [HierarchyAlignedPositions.alignedCenterDifference,HierarchyAlignedPositions.centerDifference,HierarchyAlignedPositions.center]
    simp only [hm j j.isLt.le,hm n le_rfl,sub_self,smul_zero]
  have hD (j : Fin n) (i : Fin 4) : wienerNorm (κ/2) 1
      (coefficients (weight (κ/4) 1) (G j i 0 0-G j i 1 0))=0 := by
    have h₀ : (0:ℝ) ≤ min (T/tau q L j) τStar := le_min (div_nonneg hT (tau_pos q L j).le) hStar
    have hh := (hDonor j i).2.2.2.1 0 ⟨le_rfl,h₀⟩
    have hle : wienerNorm (κ/2) 1 (coefficients (weight (κ/4) 1) (G j i 0 0-G j i 1 0)) ≤ 0 := by
      simpa only [zero_div,mul_zero,sub_zero,intervalIntegral.integral_same] using hh
    exact le_antisymm hle (RadialExteriorMonomialBounds.wienerNorm_nonneg ..)
  have hE : coordinateMaximum q L κ Λ μ n Φ G 0=0 := by
    have hp' (j : Fin n) : actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=actualParameters q L (μ 0) j (Φ j.castSucc 0) 0 := hp j.castSucc
    simp only [coordinateMaximum,zero_div,mul_zero,sub_zero,hCc,hp',sub_self,norm_zero,Real.toNNReal_zero,hD]
    simp only [←bot_eq_zero,Finset.sup_bot,max_self]
    rfl
  change size q L κ Λ n μ Φ G 0=0
  have hF : actualParameters q L (μ 1) n (Φ (Fin.last n) 1) 0=actualParameters q L (μ 0) n (Φ (Fin.last n) 0) 0 :=
    hp (Fin.last n)
  simp only [size,hF,sub_self,smul_zero,norm_zero,hE,add_zero]

/-- Closed continuity from original transports and the fixed graph and
chart histories, then composition with the true receiver clock. -/
theorem continuous {q L H T κ Λ J R M C τStar : ℝ} {n : ℕ}
    (hH : 0 < H) (hTH : T ≤ H) (hT : 0 ≤ T) (hκ : 0 < κ)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {Ω₀ : Fin 2 → Plane → ℝ} {X Y : Fin 2 → ℝ → Plane → Plane}
    (hF : ∀ h, Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω h t)) (X h) (Y h))
    (hTr : ∀ h, Flow.ExactTransportOn H (Ω h) (Ω₀ h) (X h))
    (h1 : ∀ h, MemLp (Ω₀ h) 1 volume) (hTop : ∀ h, MemLp (Ω₀ h) ⊤ volume)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (hTag : ∀ h k, k ≤ n → ∀ i, Flow.ExactTransportOn H (μ h k i) (μ₀ h k i) (X h))
    (hTag1 : ∀ h k, k ≤ n → ∀ i, MemLp (μ₀ h k i) 1 volume) (hCS : ∀ h k, k ≤ n → ∀ i, HasCompactSupport (μ₀ h k i))
    (hMeas : ∀ h k, k ≤ n → ∀ i, AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hDonor : ∀ (j : Fin n) (i : Fin 4), DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M)
      (C:=C) (τStar:=τStar) hκ N strength μ j i (G j i))
    (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar) :
    ContinuousOn (size q L κ Λ n μ Φ G) (Icc 0 T) ∧ ∀ S, tau q L n*S ≤ T →
    ContinuousOn (fun s => size q L κ Λ n μ Φ G (tau q L n*s)) (Icc 0 S) := by
  have hE := (ActualCoarseCoordinateContinuity.coordinate_maximum hH hTH hT hκ hF hTr h1 hTop N μ μ₀ hTag hTag1 hCS hMeas
    Φ G hClosed hDonor hClock).1
  let P := fun (h : Fin 2) => actualParameters q L (μ h) n (Φ (Fin.last n) h)
  have hp (h : Fin 2) : ContinuousOn (P h) (Icc 0 T) := ((hClosed (Fin.last n)).1 h).2
  have hξ (h : Fin 2) : ContinuousOn (fun t => (P h t).2.2) (Icc 0 T) := (hp h).snd.snd
  have hScaled : ContinuousOn (fun t => (positionRatio q L n)⁻¹ • ((P 1 t).2.2-(P 0 t).2.2)) (Icc 0 T) :=
    (continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul ((hξ 1).sub (hξ 0))
  have hW : ContinuousOn (size q L κ Λ n μ Φ G) (Icc 0 T) :=
    (((hp 1).sub (hp 0)).norm.add hScaled.norm).add hE
  refine ⟨hW,?_⟩
  intro S hEnd
  exact hW.comp (continuous_const.mul continuous_id).continuousOn fun s hs =>
    ⟨mul_nonneg (tau_pos q L n).le hs.1,(mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le).trans hEnd⟩

/-- On the two given Euler histories choose the original lifted charts
once, for every receiver up to n. The graph family on the available
donor clocks can then be used in the same anchored comparison. -/
theorem on_original_histories : ∃ Cres > 0, ∃ Cphase > 0,
    ∀ {q L B δ rn CQ T κ Λ J R M C τStar : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 →
    (∀ m, B*ReferenceBox.width q L m < 1/16) → n < N → 0 < T → T ≤ 1 → 0 ≤ τStar →
    ∀ (hκ : 0 < κ) (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ ψ : ℝ,
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ n, CenteredChart.axesCLM (fun i => center (density (d q L j) 1 (μ 1 j i t))) ∈
      SourceQuietChartClosure.sourceBox) →
    ∃ Φ : Fin (n+1) → Fin 2 → ℝ → ℝ,
      (∀ (j : Fin (n+1)) h, PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) ∧
      (∀ j : Fin (n+1), ActualReceiverCenteredPaths.ChartRows q L T j μ (Φ j)) ∧
      ClosedParameterData q L T n μ Φ ∧ HierarchyQuietSelectedCommonLowerJetsC1.ActualParameterJetsData q L T n N Ω μ Φ ∧
      (∀ (j : Fin (n+1)) (φ : ℝ → ℝ), OriginalReceiverStoppedCharts.QuietLift q L j (μ 0) φ → EqOn φ (Φ j 0) (Icc (0:ℝ) T)) ∧
      ∀ G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ,
        (∀ (j : Fin n) (i : Fin 4), DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M)
          (C:=C) (τStar:=τStar) hκ (fun _ => N) strength μ j i (G j i)) → (∀ j : Fin n, T/tau q L j ≤ τStar) →
        size q L κ Λ n μ Φ G 0=0 ∧ ContinuousOn (size q L κ Λ n μ Φ G) (Icc 0 T) ∧
        ∀ S, tau q L n*S ≤ T → ContinuousOn (fun s => size q L κ Λ n μ Φ G (tau q L n*s)) (Icc 0 S) := by
  obtain ⟨Cres,hr,Cphase,hp,hFam⟩ := OriginalFamilyParameterCompatibilityHelper.exists_constants
  refine ⟨Cres,hr,Cphase,hp,?_⟩
  intro q L B δ rn CQ T κ Λ J R M C τStar N n hq₀ hq hL hScale hδ hδmax hWidth hn hT hT1 hStar hκ p u eQ eT
    hQuiet hTag hLower ψ
  dsimp only
  intro hBox
  obtain ⟨Φ,hPh,hRows,hCl,hJ,hEq⟩ := hFam hq hL hScale hδ hδmax hWidth p u eQ eT hQuiet hTag hLower ψ n hn T hT hT1 hBox
  refine ⟨Φ,hPh,hRows,hCl,hJ,hEq,?_⟩
  intro G hDonor hClock
  refine ⟨initial hn hT.le hStar hκ p u eQ eT hLower ψ Φ G hPh hDonor,?_⟩
  obtain ⟨hFQ,hΩQ,h1Q,hTopQ,_,hTrQ,hPropsQ,_⟩ :=
    QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  obtain ⟨hFT,hΩT,h1T,hTopT,_,hTrT,hPropsT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω₀ := fun h : Fin 2 => if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X := fun h : Fin 2 => if h=0 then (eQ p).flow else (eT ψ).flow
  let Y := fun h : Fin 2 => if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ₀ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  apply continuous (Ω:=Ω) (Ω₀:=Ω₀) (X:=X) (Y:=Y) zero_lt_one hT1 hT.le hκ
    _ _ _ _ (fun _ => N) _ μ₀ _ _ _ _ Φ G hCl hDonor hClock
  · intro h; fin_cases h <;> first | exact hFQ | exact hFT
  · intro h; fin_cases h <;> first | exact hΩQ | exact hΩT
  · intro h; fin_cases h <;> first | exact h1Q | exact h1T
  · intro h; fin_cases h <;> first | exact hTopQ | exact hTopT
  · intro h j hj i; fin_cases h <;> first | exact hTrQ j i | exact hTrT j i
  · intro h j hj i; fin_cases h <;> first | exact (hPropsQ j (hj.trans hn.le) i).1 | exact (hPropsT j (hj.trans hn.le) i).1
  · intro h j hj i; fin_cases h <;> first | exact (hPropsQ j (hj.trans hn.le) i).2.2.2.2.1 | exact (hPropsT j (hj.trans hn.le) i).2.2.2.2.1
  · intro h j hj i; fin_cases h <;> first | exact (hPropsQ j (hj.trans hn.le) i).2.2.2.2.2 | exact (hPropsT j (hj.trans hn.le) i).2.2.2.2.2

end EulerLean.Patch.PresectionEntryDiscrepancy
