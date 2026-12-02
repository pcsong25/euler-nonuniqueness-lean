import EulerLean.Patch.MaterialSignedFirstContact

/-! The positive expanding crossing and strict unit impulse on the
same original material prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialPositiveCrossing
open Set Euler Vortex Scales ReceiverShootingPhaseInterval ReceiverFineWeightedIntegral WeightedWienerSpace
open MaterialSignedFirstContact SelectedMaterialSignedGrowth StoppedWeightedReceiverCrossing

/-- The first positive target, with strict earlier expanding levels and
a uniformly improved material impulse through the endpoint. -/
def Reached (q L Λ te θ ζ tol Cz Mr ent A Cboot hStar : ℝ) (N n : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (φQ : ℝ → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) : Prop :=
  let H := schedule lambda ent cw hStar*(1+ell q L n)
  let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let X := fun s=>‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Φ s).2.2‖
  ∃ v ∈ Ioc (0:ℝ) H, ent < v ∧ D v=hStar ∧ (∀ s ∈ Ico (0:ℝ) v, |D s| < hStar) ∧
    (∀ s ∈ Icc (0:ℝ) v, X s ≤ 1/2 ∧ |D s| ≤ hStar ∧ -hStar < D s) ∧
    Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G

/-- The unweighted comparison may select different real lifts and lower
graphs. The two physical observables used here are independent of the
lift and can therefore be compared on precisely the same original tags. -/
theorem of_unit_improvement {q L Λ te θ ζ tol Cz Mr ent A Cboot hStar : ℝ} {N n : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {φQ : ℝ → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (Ψ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (hContact : Contact q L Λ te θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G) :
    let H := schedule lambda ent cw hStar*(1+ell q L n)
    let X := fun s=>‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Ψ s).2.2‖
    (∀ v ∈ Ioc (0:ℝ) H, (∀ s ∈ Ioo (0:ℝ) v, X s ≤ 1) →
      (∀ s ∈ Icc (0:ℝ) v, |(actualDifference q L te n μ Ψ s).1.2.1| ≤ hStar) →
      ∀ s ∈ Icc (0:ℝ) v, X s ≤ 1/2) →
    Reached q L Λ te θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G := by
  dsimp only
  intro hUnit
  obtain ⟨v,hv,hHit,hPrior,hWeak,hP⟩ := hContact
  have hImproved := hUnit v hv (fun s hs=>(hWeak s (Ioo_subset_Icc_self hs)).1)
    (fun s hs=>(hWeak s hs).2.1)
  have hPositive := hHit.resolve_left (fun hi=>by
    have hLe := hImproved v ⟨hv.1.le,le_rfl⟩
    change ‖(positionRatio q L n)⁻¹ • (actualDifference q L te n μ Ψ v).2.2‖=1 at hi
    rw [hi] at hLe
    norm_num at hLe)
  exact ⟨v,hv,hPositive.1,hPositive.2,fun s hs=>(hPrior s hs).2,
    fun s hs=>⟨hImproved s hs,(hWeak s hs).2⟩,hP⟩

end EulerLean.Patch.MaterialPositiveCrossing
