import EulerLean.Patch.RadialCoreFieldRegularity
import EulerLean.Patch.CompactStreamVorticityC0Path

/-!
# Actual core-field data from a closed-C0 compact exterior stream

Only closed-time continuity of the ACTUAL spatial gradient and Hessian,
spatially smooth slices, and ONE compact scalar carrier are assumed.
The fixed rotation/Riesz map identifies the original spatial velocity
Jacobian before compactness supplies finite global bounds. The primary
spatial mean-value theorem gives a uniform spatial Lipschitz estimate.
A continuous clock taking values in the original physical slab and the
SAME continuous center then give the literal eta-scaled regular field.
The proved generic radial-field theorem supplies its singular rows,
continuous probability-patch mean, bounded speed and spatial Osgood law.

Source PDF p.86, the auxiliary prescribed-exterior construction. No time
jet, temporal Lipschitz estimate, joint time infinity, transported density,
contour equation, flow or desired regularity certificate is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RadialCoreFieldC0Regularity
open Set Filter MeasureTheory Euler RadialCoreFieldRegularity
open scoped Topology ENNReal

theorem field_data {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, P (t,x)=0)
    (hP : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) :
    ContinuousOn (StreamTestDerivatives.streamTest P) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ
        (fun x => StreamTestDerivatives.streamTest P (p.1,x)) p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∃ B ≥ 0, ∃ L ≥ 0,
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖StreamTestDerivatives.streamTest P (t,x)‖ ≤ B) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ
          (fun y => StreamTestDerivatives.streamTest P (t,y)) x‖ ≤ L) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x y,
          ‖StreamTestDerivatives.streamTest P (t,x)-StreamTestDerivatives.streamTest P (t,y)‖ ≤ L*‖x-y‖ := by
  let J : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
    (ContinuousLinearMap.mul ℝ Plane Complex.I).comp
      (InnerProductSpace.toDual ℝ Plane).symm.toLinearIsometry.toContinuousLinearMap
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      HasFDerivAt (fun y => StreamTestDerivatives.streamTest P (t,y))
        (J.comp (fderiv ℝ (fderiv ℝ (fun y => P (t,y))) x)) x := by
    change HasFDerivAt (J ∘ fderiv ℝ (fun y => P (t,y))) _ x
    exact J.hasFDerivAt.comp x
      ((((contDiff_infty_iff_fderiv.mp (hP t ht)).2).differentiable (by simp)) x).hasFDerivAt
  have hV := CompactStreamVorticityC0Path.continuous_field hG
  have hDV : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ
      (fun x => StreamTestDerivatives.streamTest P (p.1,x)) p.2) (Icc (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_const.clm_comp hH).congr (fun p hp => (hD p.1 hp.1 p.2).fderiv)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hV.mono (prod_mono subset_rfl (subset_univ K)))
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hDV.mono (prod_mono subset_rfl (subset_univ K)))
  have hVB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      ‖StreamTestDerivatives.streamTest P (t,x)‖ ≤ max B 0 := by
    by_cases hx : x ∈ K
    · exact (hB (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
    · rw [(CompactStreamVorticityC0Path.zero_outside hK.isClosed hs ht hx).2,norm_zero]
      exact le_max_right _ _
  have hDB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      ‖fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y)) x‖ ≤ max L 0 := by
    by_cases hx : x ∈ K
    · exact (hL (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
    · have hS : tsupport (fun y => StreamTestDerivatives.streamTest P (t,y)) ⊆ K := by
        apply closure_minimal _ hK.isClosed
        intro y hy
        by_contra hn
        exact hy ((CompactStreamVorticityC0Path.zero_outside hK.isClosed hs ht hn).2)
      have hFD : tsupport (fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y))) ⊆ K :=
        (tsupport_fderiv_subset ℝ).trans hS
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hFD hh)),norm_zero]
      exact le_max_right _ _
  refine ⟨hV,hDV,max B 0,le_max_right _ _,max L 0,le_max_right _ _,hVB,hDB,?_⟩
  intro t ht x y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun z _ => (hD t ht z).differentiableAt) (fun z _ => hDB t ht z)
    convex_univ (mem_univ y) (mem_univ x)

theorem compact_stream_properties {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {R : A → ℝ → ℝ} (hR : Continuous (Function.uncurry R)) (hRhi : ∀ a θ, R a θ ≤ 2)
    (hMass : ∀ a, (∫ y : Plane, RadialAreaCentroid.density (R a) y)=1)
    {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, P (t,x)=0)
    (hP : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    {clock : A → ℝ} {c : A → Plane} (hclock : Continuous clock)
    (hRange : ∀ a, clock a ∈ Icc (0 : ℝ) T) (hc : Continuous c)
    {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    Continuous (RadialPatchMeanContinuity.mean R (regular η P clock c)) ∧
      Continuous (fun p : A × Plane => field ε R (regular η P clock c) p.1 p.2) ∧
      ∃ U ≥ 0, ∃ C ≥ 0, (∀ a y, ‖field ε R (regular η P clock c) a y‖ ≤ U) ∧
        (∀ a, ‖RadialPatchMeanContinuity.mean R (regular η P clock c) a‖ ≤ U) ∧
        ∀ Ao : ℝ, 1 ≤ Ao → ∀ a x y, ‖x-y‖ ≤ Ao →
          ‖field ε R (regular η P clock c) a x-field ε R (regular η P clock c) a y‖ ≤
            C*Osgood.osgoodModulus Ao ‖x-y‖ := by
  obtain ⟨hV,_,B,hB,L,hL,hBound,_,hLip⟩ := field_data hK hs hP hG hH
  have hReg : Continuous (fun p : A × Plane => regular η P clock c p.1 p.2) := by
    exact (hV.comp_continuous ((hclock.comp continuous_fst).prodMk
      ((hc.comp continuous_fst).add (continuous_snd.const_smul η)))
      (fun p => ⟨hRange p.1,mem_univ _⟩)).const_smul η
  have hGB (a : A) (y : Plane) : ‖regular η P clock c a y‖ ≤ η*B := by
    rw [regular,norm_smul,Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (hBound _ (hRange a) _) hη.le
  have hGL (a : A) (x y : Plane) :
      ‖regular η P clock c a x-regular η P clock c a y‖ ≤ (η^2*L)*‖x-y‖ := by
    have he : c a+η • x-(c a+η • y)=η • (x-y) := by module
    have hh := hLip (clock a) (hRange a) (c a+η • x) (c a+η • y)
    rw [he,norm_smul,Real.norm_of_nonneg hη.le] at hh
    change ‖η • _-η • _‖ ≤ _
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left hh hη.le).trans_eq (by ring)
  exact (RadialCoreFieldRegularity.properties (G := regular η P clock c) hR hRhi hMass hReg
    (mul_nonneg hη.le hB) (mul_nonneg (sq_nonneg η) hL) hGB hGL ε).2

end EulerLean.Patch.RadialCoreFieldC0Regularity
