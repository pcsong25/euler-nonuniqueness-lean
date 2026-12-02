import EulerLean.Patch.MatchedTriggeredOutgoingImpulse

/-! Printed pp. 39–44, 69. Carry the same outgoing material monitors and
both pair energies to a shorter stopped slab with its own reference.
The geometry error uses the shorter elapsed clock as well. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingStageRestriction
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open scoped ENNReal Topology

private theorem pair_restrict {r R C η S U age : ℝ} (hU : 0 ≤ U) (hUS : U ≤ S)
    {μ : Fin 2 → ℝ → Plane → ℝ} {w : ℝ → Plane → Plane} {P : ℝ × Plane → ℝ} {B : Set Plane}
    (h : GivenNeutralPairMomentSupportC1.Properties r R C η S age μ w P B) :
    GivenNeutralPairMomentSupportC1.Properties r R C η U age μ w P B := by
  obtain ⟨hP,hPx,hC1,hC2,hcP,hB,hSupp,hMatch,hLaw,hE,h24⟩ := h
  have hI : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hUS
  have hu : uIcc (0:ℝ) U ⊆ uIcc 0 S := by simpa only [uIcc_of_le hU,uIcc_of_le (hU.trans hUS)] using hI
  refine ⟨hP,hPx,hC1,hC2,hcP,hB,hSupp,fun i t ht => hMatch i t (hI ht),
    ⟨hLaw.1.mono_measure (Measure.restrict_mono hI le_rfl),hLaw.2.1.mono hu,
      hLaw.2.2.1.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hUS) le_rfl)),
      fun t ht => hLaw.2.2.2 t (hI ht)⟩,fun t ht => hE t (hI ht),fun t ht => h24 t (hI ht)⟩

private theorem restrict_ac {E : Type*} [PseudoMetricSpace E] {S U : ℝ} (hU : 0 ≤ U) (hUS : U ≤ S)
    {f g : ℝ → E} (hf : AbsolutelyContinuousOnInterval f 0 S) (he : EqOn f g (Icc 0 U)) :
    AbsolutelyContinuousOnInterval g 0 U := by
  have hi : uIcc (0:ℝ) U ⊆ uIcc 0 S := by
    simpa only [uIcc_of_le hU,uIcc_of_le (hU.trans hUS)] using (Icc_subset_Icc (le_refl (0:ℝ)) hUS)
  exact TransportMoment.absolutelyContinuousOnInterval_congr (hf.mono hi) (by rwa [uIcc_of_le hU])

private theorem restrict_jet {S U : ℝ} (hU : 0 ≤ U) (hUS : U ≤ S) {f g : ℝ → Plane}
    (he : EqOn f g (Icc 0 U)) (hf : AbsolutelyContinuousOnInterval f 0 S ∧
      ∀ s ∈ Ioo (0:ℝ) S, HasDerivAt f (deriv f s) s) :
    AbsolutelyContinuousOnInterval g 0 U ∧ ∀ s ∈ Ioo (0:ℝ) U, HasDerivAt g (deriv g s) s := by
  refine ⟨restrict_ac hU hUS hf.1 he,?_⟩
  intro s hs
  have hg : g =ᶠ[𝓝 s] f := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact (he (Ioo_subset_Icc_self hx)).symm
  exact ((hf.2 s ⟨hs.1,hs.2.trans_le hUS⟩).congr_of_eventuallyEq hg).differentiableAt.hasDerivAt

/-- A shorter outgoing interval retains the original potentials, every
component row and the genuine geometry with the shortened error budget.
The actual reference identity is needed only on the available slab. -/
theorem restrict_stage {q L T H tin S U rn ap Rp Cp Cg K E : ℝ} {N n : ℕ}
    (hU : 0 ≤ U) (hUS : U ≤ S) (hHT : H ≤ T) (hEnd : tin+tau q L n*U ≤ H)
    (hK : 1 ≤ K) (hCg : 0 ≤ Cg) (hE : 0 ≤ E)
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {rot : Circle}
    (hRef : ∀ t ∈ Icc tin H, CanonicalClusterExteriorReferenceC1.reference H Ω (Gamma q L n) (μ n) tin t =
      CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μ n) tin t)
    (hStage : OutgoingStageData q L T tin S rn ap Rp Cp Cg K E N n Ω μ u rot) :
    OutgoingStageData q L H tin U rn ap Rp Cp Cg K E N n Ω μ u rot := by
  let τ := tau q L n
  let d := Scales.d q L n
  let m := HierarchyRemoteClockCapsC1.clockCap q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun s i => TransportMoment.centroid (ν i) s
  let z := SourceArcCenteredReference.reference rot u
  let c := fun V s => d⁻¹ • CanonicalClusterExteriorReferenceC1.reference V Ω (Gamma q L n) (μ n) tin (time tin τ s)
  let A := fun s => GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let B := fun s => GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let F := fun V s => GeneralPairs.m₁ (y s)-c V s-GeneralPairs.m₁ (z s)
  let G := fun V s => GeneralPairs.m₂ (y s)-c V s-GeneralPairs.m₂ (z s)
  let Ev := fun s => ‖A s‖+‖B s‖
  let Em := fun V s => ‖F V s‖+‖G V s‖
  have hI : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hUS
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : c T s = c H s := by
    have ht : time tin τ s ∈ Icc tin H := ⟨le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
    exact congrArg (fun x : Plane => d⁻¹ • x) (hRef _ ht).symm
  have hF : EqOn (F T) (F H) (Icc (0:ℝ) U) := fun s hs => by dsimp only [F]; rw [hc s hs]
  have hG : EqOn (G T) (G H) (Icc (0:ℝ) U) := fun s hs => by dsimp only [G]; rw [hc s hs]
  have hEm : EqOn (Em T) (Em H) (Icc (0:ℝ) U) := fun s hs => by dsimp only [Em]; rw [hF hs,hG hs]
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hAll,hm,hmS,hCenters,hJets,hEvAC,hEmAC,hNonneg,hGrow,hGeom,hRate⟩ := hStage
  refine ⟨Pa,Ba,Pb,Bb,pair_restrict hU hUS hPa,pair_restrict hU hUS hPb,fun s hs => hAll s (hI hs),
    hm,(mul_le_mul_of_nonneg_left hUS hm.le).trans hmS,fun s hs => hCenters s (hI hs),?_,
    restrict_ac hU hUS hEvAC (show EqOn Ev Ev _ from fun _ _ => rfl),restrict_ac hU hUS hEmAC hEm,
    fun s => ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),add_nonneg (norm_nonneg _) (norm_nonneg _)⟩,?_,?_,?_⟩
  · intro f hf
    change f ∈ ({A,B,F H,G H} : Set (ℝ → Plane)) at hf
    change ∀ f ∈ ({A,B,F T,G T} : Set (ℝ → Plane)), _ at hJets
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact restrict_jet hU hUS (show EqOn A A _ from fun _ _ => rfl) (hJets A (by simp))
    · exact restrict_jet hU hUS (show EqOn B B _ from fun _ _ => rfl) (hJets B (by simp))
    · exact restrict_jet hU hUS hF (hJets (F T) (by simp))
    · exact restrict_jet hU hUS hG (hJets (G T) (by simp))
  · intro s hs
    change Ev s ≤ _ ∧ Em H s ≤ _
    rw [←hEm hs]
    exact hGrow s (hI hs)
  · intro s hs
    refine ⟨?_,(hGeom s (hI hs)).2⟩
    have hQ : GeneralPairs.q (y s)-GeneralPairs.q (z s) = F T s-G T s := by
      unfold GeneralPairs.q
      dsimp only [F,G]
      symm
      rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]
    have hsK : 1+s ≤ K+s := add_le_add hK le_rfl
    have hsm : m*s ≤ m*U := mul_le_mul_of_nonneg_left hs.2 hm.le
    have hg := (hGrow s (hI hs)).2
    change Em T s ≤ Cg*(E*(1+s)+m*(s+s^2)) at hg
    change ‖GeneralPairs.q (y s)-GeneralPairs.q (z s)‖ ≤ Cg*(E+m*U)*(K+s)
    rw [hQ]
    calc
      _ ≤ Em T s := norm_sub_le _ _
      _ ≤ Cg*(E*(1+s)+m*(s+s^2)) := hg
      _ = Cg*((E+m*s)*(1+s)) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl hsm) hsK
          (by linarith only [hs.1]) (add_nonneg hE (mul_nonneg hm.le hU))) hCg
  · intro k hk s hs ht
    exact hRate k hk s (hI hs) ⟨ht.1,ht.2.trans_le hHT⟩

/-- At the top, the genuine unit's first outgoing section is its actual
initial trace. The original angle rotates this section exactly once. -/
theorem of_top {q L rn ap Rp Cp Cg K T : ℝ} {N : ℕ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Ω : ℝ → Plane → ℝ} {u : ℝ → VortexState} {rot : Circle}
    (h : TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T N μ Ω u rot) :
    OutgoingStageData q L T 0 (T/tau q L N) rn ap Rp Cp Cg K ((eta q L N)^2) N N Ω μ u rot := by
  obtain ⟨Pa,Ba,Pb,Bb,hPa,hPb,hAll,hm,hmS,hCent,hJet,hEv,hEm,hNon,hGrow,hGeom,hRate,_,_⟩ := h
  exact ⟨Pa,Ba,Pb,Bb,hPa,hPb,hAll,hm,hmS,hCent,hJet,hEv,hEm,hNon,hGrow,hGeom,hRate⟩

end EulerLean.Patch.OutgoingStageRestriction
