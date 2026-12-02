import EulerLean.Patch.OutgoingStageRestriction
import EulerLean.Patch.MatchedOutgoingPhysicalGradient
import EulerLean.Scales.TriggeredOutgoingInitialParameters

/-! Printed pp. 40–45, 69. The finest cluster is placed on the outgoing
section at physical zero. Its genuine initial impulse, both pair energies,
and the common material carriers all hold on one positive prefix.
There is no preceding saddle or arc stage for this cluster. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TopOutgoingInitialStage
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CorrectedEnergyStatic SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper TriggeredFixedArcEntryImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The empty elapsed interval has only its physical zero trace. All
statements here follow from true first moments, impulse and offset at zero. -/
private theorem zero_entry {q L δ C : ℝ} {k : ℕ} (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) :
    let n := k+1
    let d := d q L n
    let Γ := Gamma q L n
    let ρ := fun i => CanonicalSpatialRescaling.density d 1 (μ n i 0)
    let ω := ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n)
    let I := TransportMoment.centroid ω
    let ξ := (CenteredChart.axesCLM (fun i => center (ρ i))).2
    (∀ i, Integrable (fun x : Plane => μ n i 0 x • x) volume ∧
      Integrable (fun x : Plane => ρ i x • x) volume ∧ center (ρ i) = d⁻¹ • center (μ n i 0)) →
    Integrable (fun x : Plane => ω 0 x • x) volume → I 0 = 0 → ξ = 0 →
      TriggeredEntryData q L δ 0 C n n μ 0 := by
  dsimp only
  intro hMom hI hZero hξ B hq p v e he ψ hμ k' hIndex Z hCar hCore hChart
  have hkk : k'=k := by omega
  subst k'
  dsimp only
  refine ⟨⟨hI,hZero,?_⟩,?_⟩
  · intro t ht
    have : t=0 := le_antisymm ht.2 ht.1
    subst t
    exact ⟨hMom,by simp only [hZero,hξ,smul_zero],by simp only [hZero,norm_zero,mul_zero,zero_mul,le_refl],
      by simp only [hξ,norm_zero,mul_zero,zero_mul,le_refl]⟩
  · intro s hs
    have : s=0 := le_antisymm hs.2 hs.1
    subst s
    simp only [time,mul_zero,add_zero,hZero,norm_zero,zero_mul,le_refl]

private theorem impulse_from_zero {A H d Γ M F t C : ℝ}
    (hH : 0 ≤ H) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hM : 0 ≤ M) (hM64 : M ≤ 64) (hA : A ≤ C) (h7 : 7 ≤ C)
    (hb : F ≤ H*Γ*(A*d^2*t+7*Γ*t^2)*Real.exp (M*t)) :
    F ≤ C*Real.exp 64*H*(Γ*d^2*t+Γ^2*t^2) := by
  have he : Real.exp (M*t) ≤ Real.exp 64 := Real.exp_le_exp.mpr
    ((mul_le_of_le_one_right hM ht1).trans hM64)
  have hcost : A*d^2*t+7*Γ*t^2 ≤ C*(d^2*t+Γ*t^2) := by
    rw [mul_add]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg d) ht))
      (mul_le_mul_of_nonneg_right h7 (mul_nonneg hΓ (sq_nonneg t)))
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 7).trans h7
  calc
    _ ≤ _ := hb
    _ ≤ (H*Γ*(C*(d^2*t+Γ*t^2)))*Real.exp 64 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcost (mul_nonneg hH hΓ)) he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The initially prepared outgoing donor, its full-age impulse and all
physical macro carriers on one positive horizon. -/
def InitialStage (q L δ rn ap Rp Cp Cg K : ℝ) (k : ℕ)
    (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (ψ : ℝ) : Prop :=
  let n := k+1
  let E := (eta q L n)^2
  ∃ T > 0, T ≤ 1 ∧
  let S := T/tau q L n
  0 < S ∧ Cg*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S) ≤ 1/8 ∧
  (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ n, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
    y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y = 0) ∧
  OutgoingStageData q L T 0 S rn ap Rp Cp Cg K E n n Ω μ u (Circle.exp ψ) ∧
  FullAgeImpulseData T q L δ 0 4 K 0 0 S n k Ω μ

/-- The top state, chosen scale and original angle are fixed before the
positive horizon is extracted. The previous arc length in the common
full-age formula is exactly zero. -/
private theorem at_large_scale {q δ Cg : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hCg : 1 ≤ Cg)
    (B : ℝ) (u : ℝ → VortexState) (Lbase : ℝ) :
    ∃ L₀ ≥ Lbase, ∀ L ≥ L₀, Real.log 8 ≤ L ∧ ∀ {rn ap Rp Cp K : ℝ} {hq₀ : 1 < q}, 16 ≤ K →
      ∀ (k : ℕ) (p : Parameters q L B (k+1))
        {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e →
      ∀ ψ : ℝ,
      let n := k+1
      let Ω := (e ψ).vorticity
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let ω := ClusterEnergy.vorticity (fun i => Gamma q L n*strength i) (fun i => μ n i 0)
      (∃ T₀ > 0, T₀ ≤ 1 ∧ 0 < T₀/tau q L n ∧
        (∀ t ∈ Icc (0:ℝ) T₀, TransportedCanonicalReference.reference T₀ Ω t = TransportedCanonicalReference.reference 1 Ω t ∧
          CanonicalClusterExteriorReferenceC1.reference T₀ Ω (Gamma q L n) (μ n) 0 t =
            CanonicalClusterExteriorReferenceC1.reference 1 Ω (Gamma q L n) (μ n) 0 t) ∧
        Integrable (fun x : Plane => ω x • x) volume ∧ (∫ x : Plane, ω x • x) = 0 ∧
        TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rp Cp Cg K T₀ n μ Ω u (Circle.exp ψ)) →
      InitialStage q L δ rn ap Rp Cp Cg K k Ω μ u ψ := by
  obtain ⟨_,_,Lg,hLg,_,hGrow⟩ := OutgoingPairGrowthGuardSmall.exists_threshold hq hCg Lbase
  have hLate : ∀ᶠ L : ℝ in atTop, Lg ≤ L ∧ Real.log 8 ≤ L ∧
      (∀ j, B*ReferenceBox.width q L j < 1/16) ∧
      (∀ j, Scales.a q L j+max 2 ‖centralState (u 0).1 (u 0).2‖*d q L j ≤ δ*R L j/2) := by
    filter_upwards [eventually_ge_atTop Lg,eventually_ge_atTop (Real.log 8),
      ReferenceBox.eventually_all_small (B:=|B|) hq (abs_nonneg B) (by norm_num : (0:ℝ)<1/16),
      TriggeredInitialCarrierParameters.eventually_initial_margin hq hδ (u 0)] with L hLgL hL hw hm
    refine ⟨hLgL,hL,fun j => ?_,hm.2⟩
    apply lt_of_le_of_lt _ (hw.2 j)
    exact mul_le_mul_of_nonneg_right (le_abs_self B)
      (add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _))
  obtain ⟨L₀,hAfter⟩ := eventually_atTop.mp hLate
  refine ⟨L₀,hLg.trans (hAfter L₀ le_rfl).1,?_⟩
  intro L hL₀
  obtain ⟨hLgL,hL,hBox,hMargin⟩ := hAfter L hL₀
  refine ⟨hL,?_⟩
  intro rn ap Rp Cp K hq₀ hK k p e he ψ
  dsimp only
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω := (e ψ).vorticity
  let τ := tau q L n
  let Γ := Gamma q L n
  let E := (eta q L n)^2
  let I := TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ n))
  have hτ := tau_pos q L n
  have hL0 := (L_pos_of_log_eight_le hL).le
  intro hTop
  obtain ⟨T₀,hT₀,hT₀1,_,hRefs,hIZ,hIzero,hComp⟩ := hTop
  obtain ⟨M,_,_,hTM,_,_,hMacro⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix
    p (u 0) hq hL0 hδ hBox hMargin he
  let TM := QuietHierarchyInitialCarrier.prefixTime q L δ M n
  let T := min T₀ TM
  let S := T/τ
  have hT : 0 < T := lt_min hT₀ hTM
  have hTT : T ≤ T₀ := min_le_left _ _
  have hT1 := hTT.trans hT₀1
  have hS : 0 < S := div_pos hT hτ
  have hS0 : S ≤ T₀/τ := div_le_div_of_nonneg_right hTT hτ.le
  have hEnd : 0+τ*S=T := by
    dsimp only [S]
    have hp : τ ≠ 0 := hτ.ne'
    field_simp [hp]
    ring
  obtain ⟨hF,hΩ,h1,htop,hInit,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hPart : TriggeredHierarchyInitialData.initial q L B p (u 0) ψ =ᵐ[volume]
      HierarchyVelocitySplitting.density q L n strength μ₀ := Eventually.of_forall (congrFun hInit)
  have hNow (j : ℕ) (hj : j ≤ n) (i : Fin 4) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTags j hj i).2.2.2.2.2 hT1
  have hNorm := HierarchySignedImpulseNormalizationC1.at_time zero_lt_one (m:=n) (N:=n) le_rfl
    hF hΩ h1 htop μ μ₀ (fun j _ i => hTr j i) hPart (fun j hj i => (hTags j hj i).1)
    (fun j hj i => (hTags j hj i).2.1) (fun i => (hTags n le_rfl i).2.2.2.2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.2) 0 ⟨le_rfl,zero_le_one⟩
  have hZero : I 0 = 0 := hIzero
  have hξ := hNorm.2.2.2.2.1
  rw [show TransportMoment.centroid _ 0 = (0:Plane) from hZero,smul_zero] at hξ
  have hEntry : TriggeredEntryData q L δ 0 (max 52 (12*(4:ℝ)^2+4)) n n μ 0 :=
    zero_entry (q:=q) (L:=L) (δ:=δ) μ hNorm.1 hIZ hZero hξ
  have hZ := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hF hΩ h1 htop
  have hc := CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hF hΩ h1 htop
    Γ (μ n) (μ₀ n) (hTr n) (fun i => (hTags n le_rfl i).1) (fun i => (hTags n le_rfl i).2.1)
    (fun i => (hTags n le_rfl i).2.2.2.2.1) (fun i => (hTags n le_rfl i).2.2.2.2.2) (tout:=0) ⟨le_rfl,hT.le⟩
  have hStage := OutgoingStageRestriction.restrict_stage hS.le hS0 hTT hEnd.le
    ((by norm_num : (1:ℝ) ≤ 16).trans hK) (zero_le_one.trans hCg) (sq_nonneg _)
    (fun t ht => (hc t ht).trans ((hRefs t ⟨ht.1,ht.2.trans hTT⟩).2).symm)
    (OutgoingStageRestriction.of_top hComp)
  have hGuard := hGrow L hLgL
  have hClock := HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=n) (tin:=0)
    le_rfl hS.le hEnd.le hT1
  have hBudget := (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) hClock.2.1)
    (zero_le_one.trans hCg)).trans (hGuard.2.2 E (hGuard.1 n).le)
  refine ⟨T,hT,hT1,hS,hBudget,?_,hStage,?_⟩
  · intro t ht j hj i
    rw [hZ t ht]
    have htm : t ∈ Icc (0:ℝ) TM := ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
    have hCar : ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(R L j:Plane)) (3*δ*R L j/4) → μ j i t y = 0 := by
      simpa only [μ,Ω,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hj] using
        (hMacro ψ t htm ⟨j,Nat.lt_succ_of_le hj⟩ i).1
    have hRad : 3*δ*R L j/4 ≤ δ*R L j := by nlinarith only [mul_nonneg hδ.le (R_pos L j).le]
    exact hCar.mono fun y hy hout => hy fun hin => hout (Metric.closedBall_subset_closedBall hRad hin)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRate,hGrowth,_⟩ := hComp
    have hIncl : Icc (0:ℝ) S ⊆ Icc 0 (T₀/τ) := Icc_subset_Icc le_rfl hS0
    have hDynamics := HierarchySignedImpulseDynamicsC1.at_index hT (m:=n) (N:=n) le_rfl
      (hF.restrict hT.le hT1) (hΩ.restrict hT1) h1 htop μ μ₀ (fun j _ i => (hTr j i).restrict hT1)
      hPart (fun j hj i => (hTags j hj i).1) (fun j hj i => (hTags j hj i).2.1)
      (fun i => (hTags n le_rfl i).2.2.2.2.1) (hNow n le_rfl)
    dsimp only [FullAgeImpulseData]
    rw [show time 0 (tau q L (k+1)) 0 = 0 by simp [time]]
    refine ⟨hEntry,fun v hv ht => hRate k rfl v (hIncl hv) ⟨ht.1,ht.2.trans_le hTT⟩,
      ⟨hDynamics,fun v hv => hGrowth k rfl v (hIncl hv)⟩,?_⟩
    intro v hv
    let t := τ*v
    let H := 256*h L^beta q*R L k^(nu q-3)
    let C := fullAgeConstant 4 K
    have ht : 0 ≤ t := mul_nonneg hτ.le hv.1
    have hτST : τ*S ≤ T := by simpa only [zero_add] using hEnd.le
    have ht1 : t ≤ 1 := (mul_le_mul_of_nonneg_left hv.2 hτ.le).trans (hτST.trans hT1)
    have hh : h L^beta q ≤ 1 := by
      rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0) ((by norm_num : (0:ℝ)≤1).trans (one_lt_beta hq).le)
    have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (h_pos L).le _))
      (Real.rpow_nonneg (R_pos L k).le _)
    have hStageB := hGrowth k rfl v (hIncl hv)
    change ‖I (0+t)‖ ≤ (‖I 0‖+H*Γ*((14*K+12)*(d q L n)^2*t+7*Γ*t^2))*Real.exp ((64*h L^beta q)*t) at hStageB
    rw [hZero,norm_zero,zero_add,zero_add] at hStageB
    have hp := Real.rpow_nonneg (h_pos L).le (beta q)
    have hAC : 14*K+12 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h7 : 7 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    simpa only [time,zero_add] using impulse_from_zero hH (Gamma_pos q L n).le ht ht1 (mul_nonneg (by norm_num) hp)
      (show 64*h L^beta q ≤ 64 by linarith only [hh]) hAC h7 hStageB

/-- Select the top constants, and then one scale before every cutoff.
At every original angle the actual initial disks produce the short stage
directly. The two useful top concentration radius bounds are retained. -/
theorem exists_threshold {q δ rn ap : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (B Kbase : ℝ) :
    ∃ Rp > 0, Rp < 3*rn/4 ∧ Rp ≤ ap/64 ∧ ∃ Cp ≥ 1, ∃ K₀ ≥ max 16 Kbase,
    ∀ K ≥ K₀, ∃ Cg ≥ 1, ∀ a < 0, ∀ (u : ℝ → VortexState) (C₀ : ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u →
      ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, ∀ L ≥ L₀, Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
      136*h L^beta q < δ ∧ (∀ n, 3*(d q L n*rn) ≤ δ*R L n) ∧
      ∀ (k : ℕ) {hq₀ : 1 < q} (p : Parameters q L B (k+1))
        {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ ψ : ℝ,
        InitialStage q L δ rn ap Rp Cp Cg K k (e ψ).vorticity
          (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) u ψ := by
  obtain ⟨Rp,hRp,hRrn,hRap,δp,hδp,_,ηp,hηp,_,_,Cp,hCp,hRun⟩ :=
    TriggeredHierarchyTopOutgoingPrefixC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨K₀,hK₀,hChoose⟩ := TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (half_pos hap) hδp hδ hηp hrn B Kbase
  refine ⟨Rp,hRp,hRrn,by linarith only [hRap],Cp,hCp,K₀,hK₀,?_⟩
  intro K hKK
  have hK := (le_max_left 16 Kbase).trans (hK₀.trans hKK)
  obtain ⟨Cg,hCg,hStart⟩ := hRun K hK
  refine ⟨Cg,hCg,?_⟩
  intro a ha u C₀ hSource Lbase
  obtain ⟨L₁,hL₁,hCommon⟩ := at_large_scale hq hδ hCg B u Lbase
  obtain ⟨L₀,hL₀,_,hParams⟩ := hChoose K hKK (u 0) Cg hCg L₁
  refine ⟨L₀,hL₁.trans hL₀,?_⟩
  intro L hLate
  obtain ⟨hL,hScale,hBox,hEta,hMargin,hSmall,hCost,hBudget⟩ := hParams L hLate
  have hSpace (j : ℕ) : 3*(d q L j*rn) ≤ δ*R L j := by
    have hd := d_pos q L j
    have hr : 3*rn ≤ 2 := by linarith only [hrnmax,hapmax]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) ‖centralState (u 0).1 (u 0).2‖) hd.le
    have h3 := mul_le_mul_of_nonneg_right hr hd.le
    nlinarith only [h3,h2,hMargin j,(a_pos q L j).le,mul_nonneg hδ.le (R_pos L j).le]
  refine ⟨hL,hScale,hSmall,hSpace,?_⟩
  intro k hq₀ p e he ψ
  obtain ⟨hOrbit,hA,hV,hU,hC,hR,hDir,_,_⟩ := hSource
  apply (hCommon L (hL₀.trans hLate)).2 hK k p he ψ
  exact hStart hq hL hScale hδ hδmax hSmall hBox (fun j _ => (hEta j).2.1) hCost.le (hBudget (k+1))
    ha u hOrbit hA hV hU hC hR hDir p hMargin he ψ

end EulerLean.Patch.TopOutgoingInitialStage
