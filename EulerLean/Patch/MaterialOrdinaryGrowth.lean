import EulerLean.Patch.MaterialPositiveCrossing

/-! Improve the material impulse on a truncated receiver prefix,
including a prefix ending at an earlier geometric stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialOrdinaryGrowth
open Set MeasureTheory Euler Vortex Scales ReceiverShootingPhaseInterval SourceNormalizationJetsC1
open ReceiverFineWeightedIntegral ReceiverMaterialSupremum SelectedMaterialSignedGrowth WeightedWienerSpace
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1

/-- On any closed prefix with the ordinary expanding stop, continuity
and the unweighted estimates remove the provisional impulse guard.
The signed and weighted equations then hold on the same prefix. -/
theorem on_prefix {q L Λ te U T θ ζ tol Cz Mr ent A Cboot hStar bound rateBound : ℝ} {N n : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {φQ : ℝ → ℝ} {Φ Ψ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hte : 0 ≤ te) (hU : 0 ≤ U) (hEnd : time te (tau q L n) U ≤ T)
    (hClosed : ClosedParameterData q L T n μ Φ) (hCoarse : ContinuousOn (coordinateMaximum q L (1/4) Λ μ n Φ G) (Icc 0 T))
    (hζ : ζ ≤ mStar/(32*Cz)) (hTol : tol ≤ mStar/(32*(1+Cboot))) :
    let X := fun s=>‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖
    let Y := fun s=>‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Ψ s).2.2‖
    let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    (∀ v ∈ Icc (0:ℝ) U, (∀ s ∈ Ioo (0:ℝ) v,Y s ≤ 1) →
      (∀ s ∈ Icc (0:ℝ) v, |(actualDifference q L te n μ Ψ s).1.2.1| ≤ hStar) →
      ∀ s ∈ Icc (0:ℝ) v,Y s ≤ 1/2) →
    ((∀ s ∈ Ioo (0:ℝ) U,X s ≤ 1) → SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound n μ Φ G ∧
      (ζ ≤ mStar/(32*Cz) ∧ tol ≤ mStar/(32*(1+Cboot)) →
        Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G)) →
    (∀ s ∈ Icc (0:ℝ) U, |D s| ≤ hStar) →
    (∀ s ∈ Icc (0:ℝ) U,X s ≤ 1/2) ∧ SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound n μ Φ G ∧
      Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G := by
  dsimp only
  intro hUnit hSigned hLevel
  let X := fun s=>‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖
  have hCont : ContinuousOn X (Icc 0 U) :=
    ((continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul (continuous_paths hte hEnd hClosed hCoarse).1.snd.snd).norm
  have hSmall (v : ℝ) (hv : v ∈ Icc (0:ℝ) U) (hOpen : ∀ s ∈ Ioo (0:ℝ) v,X s ≤ 1) :
      ∀ s ∈ Icc (0:ℝ) v,X s ≤ 1/2 :=
    hUnit v hv hOpen (fun s hs=>hLevel s ⟨hs.1,hs.2.trans hv.2⟩)
  have hInit : X 0 ≤ 1/2 := hSmall 0 ⟨le_rfl,hU⟩ (fun s hs=>False.elim ((not_lt_of_ge hs.1.le) hs.2)) 0 ⟨le_rfl,le_rfl⟩
  have hStrict := ContinuousSupportStop.lt_of_stopped_improvement hU zero_lt_one hCont (hInit.trans_lt (by norm_num))
    (fun v hv hWeak=>hSmall v ⟨hv.1.le,hv.2⟩ (fun s hs=>hWeak s (Ioo_subset_Icc_self hs)) v ⟨hv.1.le,le_rfl⟩)
  have hOpen (s : ℝ) (hs : s ∈ Ioo (0:ℝ) U) : X s ≤ 1 := (hStrict s (Ioo_subset_Icc_self hs)).le
  obtain ⟨hW,hP⟩ := hSigned hOpen
  exact ⟨hSmall U ⟨hU,le_rfl⟩ hOpen,hW,hP ⟨hζ,hTol⟩⟩

end EulerLean.Patch.MaterialOrdinaryGrowth
