import EulerLean.Patch.MaterialSignedFirstContact

/-! Resolve the expanding-level alternatives at the actual joint endpoint.
The signed equation is used only up to that endpoint. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialSignedStoppedLevel
open Set MeasureTheory Euler Vortex Scales ReceiverShootingPhaseInterval
open SelectedMaterialSignedGrowth WeightedWienerSpace MaterialReceiverSectionPhase
open StoppedWeightedReceiverCrossing CurrentWeightedDifferenceIntegral

/-- The signed bounds exclude reaching the deadline under the ordinary
expanding guard, exclude the negative face, and locate the positive hit
strictly after the signed entrance. -/
theorem at_endpoint {q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar : ℝ} {N n : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {φQ : ℝ → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hε : 0 < epsilon q L n) (hε₁ : epsilon q L n ≤ 1) (hh : 0 < hStar) (he : 0 ≤ ent)
    (hζ : ζ ≤ mStar/(32*Cz)) (hTol : tol ≤ mStar/(32*(1+Cboot)))
    (hPhase : ∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)
    (hp : Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G) :
    let H := schedule lambda ent cw hStar*(1+ell q L n)
    let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    U ∈ Icc (0:ℝ) H → |D U| ≤ hStar → (U=H ∨ |D U|=hStar) →
    ent<U ∧ D U=hStar ∧ U<H ∧ ∀ s ∈ Icc (0:ℝ) U,-hStar<D s := by
  dsimp only
  let H := schedule lambda ent cw hStar*(1+ell q L n)
  let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  intro hU hOrd hFace
  have hw : 0 < cw := div_pos ReceiverShootingPhaseInterval.properties.1 (by norm_num)
  obtain ⟨hBefore,hBeyond⟩ := schedule_exceeds lambda_pos he hw hh hε hε₁
  obtain ⟨_,_,hEarly,hLate⟩ := hp.2.2.2.2.2.2.2.2.2.2.2 hζ hTol
  have hSign (s : ℝ) (hs : s ∈ Icc ent U) : 0<D s := by
    have h := (hLate hPhase s hs).1
    exact (mul_pos_iff_of_pos_left (show 0 < weight aR s from Real.exp_pos _)).mp ((mul_pos hw hε).trans h)
  have hShort : U<H := by
    apply lt_of_le_of_ne hU.2
    intro hEq
    have hAfter : ent ≤ U := (show ent<H from hBefore).le.trans_eq hEq.symm
    have hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 U)),lambda/2 ≤ aR s :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hp.2.2.2.1 s (Ioo_subset_Icc_self hs)).1)
    have hBound := weighted_growth hU.1 hw hε hp.2.2.1 hRate ((hLate hPhase U ⟨hAfter,le_rfl⟩).1.le)
    have hFar : hStar < cw*epsilon q L n*Real.exp ((lambda/2)*U) := by
      rw [hEq]
      exact hBeyond
    exact (not_lt_of_ge ((le_abs_self (D U)).trans hOrd)) (hFar.trans_le hBound)
  have hit : |D U|=hStar := hFace.resolve_left hShort.ne
  have hAfter : ent<U := by
    by_contra! hn
    exact (not_lt_of_ge hit.ge) (hEarly U ⟨hU.1,le_min hn le_rfl⟩)
  refine ⟨hAfter,(abs_of_pos (hSign U ⟨hAfter.le,le_rfl⟩)).symm.trans hit,hShort,?_⟩
  intro s hs
  rcases le_or_gt s ent with h | h
  · exact (abs_lt.mp (hEarly s ⟨hs.1,le_min h hs.2⟩)).1
  · exact (neg_lt_zero.mpr hh).trans (hSign s ⟨h.le,hs.2⟩)

end EulerLean.Patch.MaterialSignedStoppedLevel
