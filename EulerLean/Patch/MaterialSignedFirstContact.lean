import EulerLean.Patch.SelectedMaterialSignedGrowth

/-! The positive receiver level and the unit material impulse are
monitored together on the original signed-growth interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialSignedFirstContact
open Set MeasureTheory Euler Vortex Scales ReceiverShootingPhaseInterval SourceNormalizationJetsC1
open ReceiverFineWeightedIntegral ReceiverMaterialSupremum MaterialReceiverSectionPhase CurrentWeightedDifferenceIntegral
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1 WeightedWienerSpace
open SelectedMaterialSignedGrowth StoppedWeightedReceiverCrossing
open scoped ENNReal Topology

/-- The first contact on the source logarithmic horizon. Its endpoint
is either the unit scaled impulse or a positive expanding crossing.
Both weak guards and the strict negative face hold up to the endpoint. -/
def Contact (q L Λ te θ ζ tol Cz Mr ent A Cboot hStar : ℝ) (N k : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (φQ : ℝ → ℝ) (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ)
    (G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ) : Prop :=
  let H := schedule lambda ent cw hStar*(1+ell q L k)
  let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
  let X := fun s=>‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖
  ∃ v ∈ Ioc (0:ℝ) H, (X v=1 ∨ (ent<v ∧ D v=hStar)) ∧
    (∀ s ∈ Ico (0:ℝ) v, X s < 1 ∧ |D s| < hStar) ∧
    (∀ s ∈ Icc (0:ℝ) v, X s ≤ 1 ∧ |D s| ≤ hStar ∧ -hStar < D s) ∧
    Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G

/-- Growth is queried only on prefixes where the actual open unit
impulse guard holds. In particular, no crossing and no impulse bound
on the full candidate horizon are used to start the argument. -/
theorem on_material_witnesses {q L Λ te θ ζ tol Cz Mr ent A Cboot hStar T : ℝ} {N k : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {φQ : ℝ → ℝ} {Φ : Fin (k+1) → Fin 2 → ℝ → ℝ}
    {G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hε : 0 < epsilon q L k) (hε₁ : epsilon q L k ≤ 1) (hhStar : 0 < hStar) (hEnt : 0 ≤ ent) (hte : 0 ≤ te)
    (hClosed : ClosedParameterData q L T k μ Φ) (hCoarse : ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T))
    (hEntry : PresectionEntryDiscrepancy.size q L (1/4) Λ k μ Φ G te ≤ (min (mStar/16) 1)*epsilon q L k)
    (hζ : ζ ≤ mStar/(32*Cz)) (hTol : tol ≤ mStar/(32*(1+Cboot)))
    (hPhase : ∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ,relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) :
    let H := schedule lambda ent cw hStar*(1+ell q L k)
    let X := fun s=>‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖
    time te (tau q L k) H ≤ T →
    (∀ U ∈ Icc (0:ℝ) H, (∀ s ∈ Ioo (0:ℝ) U,X s ≤ 1) → Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G) →
    Contact q L Λ te θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G := by
  let H := schedule lambda ent cw hStar*(1+ell q L k)
  let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
  let X := fun s=>‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖
  let aR := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let M := fun s=>max (X s) (|D s|/hStar)
  have hm := ReceiverShootingPhaseInterval.properties
  have hw : 0 < cw := div_pos hm.1 (by norm_num)
  obtain ⟨hBefore,hLarger⟩ := schedule_exceeds lambda_pos hEnt hw hhStar hε hε₁
  have hH : 0 ≤ H := hEnt.trans hBefore.le
  dsimp only
  intro hEnd hRows
  have hDc := (continuous_paths hte hEnd hClosed hCoarse).1
  have hD : ContinuousOn D (Icc 0 H) := hDc.fst.snd.fst
  have hX : ContinuousOn X (Icc 0 H) := ((continuousOn_const (c:=(positionRatio q L k)⁻¹)).smul hDc.snd.snd).norm
  have hM : ContinuousOn M (Icc 0 H) := hX.sup (hD.abs.div_const hStar)
  have hX₀ : X 0 < 1 := by
    have h := ((ReceiverFineFeedbackPayment.entry_components q L (1/4) Λ te k μ Φ G).2.2.2.2.1.trans hEntry).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le)
    have h₁ : (mStar/16)*epsilon q L k ≤ mStar/16 := mul_le_of_le_one_right (div_nonneg hm.1.le (by norm_num)) hε₁
    exact (h.trans h₁).trans_lt (by linarith only [hm.2.1])
  have hFaces {V : ℝ} (hp : Prefix q L Λ te V θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G) :=
    hp.2.2.2.2.2.2.2.2.2.2.2 hζ hTol
  have hz := hRows 0 ⟨le_rfl,hH⟩ (fun s hs => False.elim ((not_lt_of_ge hs.1.le) hs.2))
  have hD₀ : |D 0| < hStar := (hFaces hz).2.2.1 0 ⟨le_rfl,le_min hEnt le_rfl⟩
  have hM₀ : M 0 < 1 := max_lt hX₀ ((div_lt_one hhStar).2 hD₀)
  have hBad : ∃ t ∈ Icc (0:ℝ) H, 1 ≤ M t := by
    by_contra hh
    have hBelow (s : ℝ) (hs : s ∈ Icc (0:ℝ) H) : M s < 1 := lt_of_not_ge (fun h=>hh ⟨s,hs,h⟩)
    have hp := hRows H ⟨hH,le_rfl⟩ (fun s hs=>(le_max_left _ _).trans (hBelow s (Ioo_subset_Icc_self hs)).le)
    have hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 H)),lambda/2 ≤ aR s :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hp.2.2.2.1 s (Ioo_subset_Icc_self hs)).1)
    have hSig := ((hFaces hp).2.2.2 hPhase H ⟨hBefore.le,le_rfl⟩).1
    have hPos := weighted_growth hH hw hε hp.2.2.1 hRate hSig.le
    have hFalse := (div_lt_one hhStar).1 ((le_max_right _ _).trans_lt (hBelow H ⟨hH,le_rfl⟩))
    exact (not_lt_of_ge ((hLarger.trans_le hPos).le.trans (le_abs_self (D H)))) hFalse
  obtain ⟨v,hv,hHit,hPrior⟩ := ContinuousSupportStop.exists_first_contact hH hM hM₀ hBad
  have hPast (s : ℝ) (hs : s ∈ Ico (0:ℝ) v) : X s < 1 ∧ |D s| < hStar :=
    ⟨(le_max_left _ _).trans_lt (hPrior s hs),(div_lt_one hhStar).mp ((le_max_right _ _).trans_lt (hPrior s hs))⟩
  have hWeak (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) : X s ≤ 1 ∧ |D s| ≤ hStar := by
    have h : M s ≤ 1 := by
      rcases hs.2.lt_or_eq with hlt | heq
      · exact (hPrior s ⟨hs.1,hlt⟩).le
      · simpa only [heq] using hHit.le
    exact ⟨(le_max_left _ _).trans h,(div_le_one hhStar).mp ((le_max_right _ _).trans h)⟩
  have hp := hRows v ⟨hv.1.le,hv.2⟩ (fun s hs=>(hPast s ⟨hs.1.le,hs.2⟩).1.le)
  obtain ⟨_,_,hEarly,hLate⟩ := hFaces hp
  have hNegative (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) : -hStar < D s := by
    rcases le_or_gt s ent with he | he
    · exact (abs_lt.mp (hEarly s ⟨hs.1,le_min he hs.2⟩)).1
    have hsgn := (hLate hPhase s ⟨he.le,hs.2⟩).1
    have hPositive := (mul_pos_iff_of_pos_left (show 0 < weight aR s from Real.exp_pos _)).mp ((mul_pos hw hε).trans hsgn)
    exact (neg_lt_zero.mpr hhStar).trans hPositive
  refine ⟨v,hv,?_,hPast,fun s hs=>⟨(hWeak s hs).1,(hWeak s hs).2,hNegative s hs⟩,hp⟩
  by_cases hx : X v=1
  · exact Or.inl hx
  have hs : |D v|/hStar=1 := by
    rcases le_total (X v) (|D v|/hStar) with hle | hle
    · simpa only [M,max_eq_right hle] using hHit
    · exact False.elim (hx (by simpa only [M,max_eq_left hle] using hHit))
  have hAbs : |D v|=hStar := (div_eq_one_iff_eq hhStar.ne').mp hs
  have hAfter : ent<v := by
    by_contra hn
    have hh := hEarly v ⟨hv.1.le,le_min (le_of_not_gt hn) le_rfl⟩
    exact (not_lt_of_ge hAbs.ge) hh
  have hsgn := (hLate hPhase v ⟨hAfter.le,le_rfl⟩).1
  have hPositive := (mul_pos_iff_of_pos_left (show 0 < weight aR v from Real.exp_pos _)).mp ((mul_pos hw hε).trans hsgn)
  exact Or.inr ⟨hAfter,(abs_of_pos hPositive).symm.trans hAbs⟩

end EulerLean.Patch.MaterialSignedFirstContact
