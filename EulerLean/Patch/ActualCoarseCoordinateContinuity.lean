import EulerLean.Patch.ActualCoarseNativePatchIdentity
import EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

/-! Closed continuity of the literal original coarse comparison maximum.
The actual moving-strip graph norms are identified with their already
proved terminal continuations only on the SAME available closed interval.
Original centroid transport and the retained closed parameter paths supply
the remaining rows. No maximum regularity or comparison estimate is input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseCoordinateContinuity
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyMatchedLowerGradientBoundC1
open WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

/-- The genuine source3.4 graph packet gives the exact physical-zero
moving-strip norm continuous through BOTH available endpoints. -/
theorem graph_norm {q L T κ Λ J R M C τStar : ℝ} {n : ℕ} (hκ : 0 < κ)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hDonor : ∀ (j : Fin n) (i : Fin 4),
      DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C)
        (τStar:=τStar) hκ N strength μ j i (G j i))
    (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar) (j : Fin n) (i : Fin 4) :
    ContinuousOn (fun t => wienerNorm (κ/2-Λ*(t/tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j i 0 ((t/tau q L j)/(eta q L j)^2)-
         G j i 1 ((t/tau q L j)/(eta q L j)^2)))) (Icc (0:ℝ) T) := by
  let τ := tau q L j
  let Hcmp := min (T/τ) τStar
  have hEq := (hDonor j i).1.2.2.1
  have hC := (hDonor j i).1.2.2.2.1
  have hNative : ContinuousOn (fun s => wienerNorm (κ/2-Λ*s) 1
      (coefficients (weight (κ/4) 1) (G j i 0 (s/(eta q L j)^2)-G j i 1 (s/(eta q L j)^2))))
      (Icc (0:ℝ) Hcmp) := hC.congr (fun s hs => (hEq s hs).symm)
  have hMap : MapsTo (fun t : ℝ => t/τ) (Icc (0:ℝ) T) (Icc 0 Hcmp) := by
    intro t ht
    refine ⟨div_nonneg ht.1 (tau_pos q L j).le,le_min ?_ ?_⟩
    · exact div_le_div_of_nonneg_right ht.2 (tau_pos q L j).le
    · exact (div_le_div_of_nonneg_right ht.2 (tau_pos q L j).le).trans (hClock j)
  exact hNative.comp (continuous_id.div_const τ).continuousOn hMap

/-- No finite maximum or graph L1 certificate is assumed. All centroids
come from the original canonical transport, before taking any maximum. -/
theorem coordinate_maximum {q L H T κ Λ J R M C τStar : ℝ} {n : ℕ}
    (hH : 0 < H) (hTH : T ≤ H) (hT : 0 ≤ T) (hκ : 0 < κ)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {Ω0 : Fin 2 → Plane → ℝ}
    {X Y : Fin 2 → ℝ → Plane → Plane}
    (hflow : ∀ h, Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω h t)) (X h) (Y h))
    (hΩtr : ∀ h, Flow.ExactTransportOn H (Ω h) (Ω0 h) (X h))
    (hΩ1 : ∀ h, MemLp (Ω0 h) 1 volume) (hΩTop : ∀ h, MemLp (Ω0 h) ⊤ volume)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (μ0 : Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ h k, k ≤ n → ∀ i, Flow.ExactTransportOn H (μ h k i) (μ0 h k i) (X h))
    (h1 : ∀ h k, k ≤ n → ∀ i, MemLp (μ0 h k i) 1 volume)
    (hc : ∀ h k, k ≤ n → ∀ i, HasCompactSupport (μ0 h k i))
    (hμ : ∀ h k, k ≤ n → ∀ i, AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hDonor : ∀ (j : Fin n) (i : Fin 4),
      DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C)
        (τStar:=τStar) hκ N strength μ j i (G j i))
    (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar) :
    ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T) ∧
    IntegrableOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T) ∧
    IntervalIntegrable (coordinateMaximum q L κ Λ μ n Φ G) volume 0 T ∧
    ∀ te S : ℝ, 0 ≤ te → 0 ≤ S → time te (tau q L n) S ≤ T →
      let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (time te (tau q L n) s)
      ContinuousOn E (Icc (0:ℝ) S) ∧ IntegrableOn E (Icc 0 S) ∧
      ∀ U ∈ Icc (0:ℝ) S, IntervalIntegrable E volume 0 U := by
  have hCenter (h : Fin 2) (k : ℕ) (hk : k ≤ n) (i : Fin 4) :
      ContinuousOn (fun t => center (μ h k i t)) (Icc (0:ℝ) T) := by
    have hAC := (CanonicalCentroidC1.centroid_c1 hH (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h)
      (htr h k hk i) (memLp_one_iff_integrable.mp (h1 h k hk i)) (hc h k hk i) (hμ h k hk i)).2.1
    change ContinuousOn (TransportMoment.centroid (μ h k i)) (Icc (0:ℝ) T)
    exact hAC.continuousOn.mono
      (show Icc (0:ℝ) T ⊆ uIcc (0:ℝ) H by rw [uIcc_of_le hH.le]; exact Icc_subset_Icc le_rfl hTH)
  have hMean (h : Fin 2) (k : ℕ) (hk : k ≤ n) :
      ContinuousOn (fun t => HierarchyAlignedPositions.center (fun h k i => center (μ h k i t)) h k)
        (Icc (0:ℝ) T) := by
    simpa only [HierarchyAlignedPositions.center,SourceRigidResidual.mean,Vortex.centroid,Pi.add_apply] using
      ((((hCenter h k hk 0).add (hCenter h k hk 1)).add (hCenter h k hk 2)).add (hCenter h k hk 3)).div_const (4:Plane)
  have hAligned (j : Fin n) : ContinuousOn
      (fun t => ‖HierarchyAlignedPositions.alignedCenterDifference L (fun h k i => center (μ h k i t)) n j‖)
      (Icc (0:ℝ) T) := by
    exact (((hMean 0 j j.isLt.le).sub (hMean 1 j j.isLt.le)).sub
      ((hMean 0 n le_rfl).sub (hMean 1 n le_rfl))).const_smul ((Scales.R L j)⁻¹) |>.norm
  have hNN : ContinuousOn (fun t => (Finset.univ : Finset (Fin n)).sup (fun j =>
      max (Real.toNNReal ‖HierarchyAlignedPositions.alignedCenterDifference L (fun h k i => center (μ h k i t)) n j‖)
        (max (Real.toNNReal ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
          actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖)
          ((Finset.univ : Finset (Fin 4)).sup (fun i => Real.toNNReal
            (wienerNorm (κ/2-Λ*(t/tau q L j)) 1 (coefficients (weight (κ/4) 1)
              (G j i 0 ((t/tau q L j)/(eta q L j)^2)-G j i 1 ((t/tau q L j)/(eta q L j)^2)))))))))
      (Icc (0:ℝ) T) := by
    apply ContinuousOn.finset_sup_apply
    intro j _
    apply (continuous_real_toNNReal.comp_continuousOn (hAligned j)).sup
    apply (continuous_real_toNNReal.comp_continuousOn ((hClosed j.castSucc).2.2.1.norm)).sup
    apply ContinuousOn.finset_sup_apply
    intro i _
    exact continuous_real_toNNReal.comp_continuousOn (graph_norm hκ N μ G hDonor hClock j i)
  have hC : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T) :=
    continuous_subtype_val.comp_continuousOn hNN
  refine ⟨hC,hC.integrableOn_compact isCompact_Icc,hC.intervalIntegrable_of_Icc hT,?_⟩
  intro te S hte hS hEnd
  dsimp only
  have hMap : MapsTo (time te (tau q L n)) (Icc (0:ℝ) S) (Icc 0 T) := by
    intro s hs
    exact ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have hClockC : Continuous (time te (tau q L n)) := by unfold time; fun_prop
  have hEC := hC.comp hClockC.continuousOn hMap
  refine ⟨hEC,hEC.integrableOn_compact isCompact_Icc,?_⟩
  intro U hU
  exact (hEC.mono (Icc_subset_Icc le_rfl hU.2)).intervalIntegrable_of_Icc hU.1

end EulerLean.Patch.ActualCoarseCoordinateContinuity
