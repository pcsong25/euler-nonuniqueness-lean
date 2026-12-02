import EulerLean.Patch.SelectedMaterialAuxiliaryComparison
import EulerLean.Patch.OriginalMaterialReceiverRemainder

/-! Material inputs of (5.22) on the same closed interval as (5.24). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialGrowthComparisonInputs
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open OriginalReceiverStoppedCharts HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open SelectedFineTriangularWeightedRemainderHelper ReceiverMaterialSupremum ReceiverFineWeightedIntegral
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedAlignedMeanC1 CurrentWeightedDifferenceIntegral
open WeightedWienerSpace ClusterCorrectedTransport
open QuietHierarchyEulerParameterFamily (Parameters)
open ActivatedDeepGradientTails MatchedOutgoingPhysicalGradient
open scoped ENNReal Topology

/-- The upper expanding stop is exactly the bound on the attained
normalized supremum of the actual scalar in the variation of constants. -/
theorem expanding_stop {q L κ Λ te S T C : ℝ} {n : ℕ} {a : ℝ → ℝ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hε : 0 < epsilon q L n) (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (tau q L n) S ≤ T)
    (hClosed : ClosedParameterData q L T n μ Φ)
    (hCoarse : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc 0 T)) (ha : IntegrableOn a (Icc 0 S)) :
    let v := components q L κ Λ te S n μ Φ G a
    (errors (epsilon q L n) v).1 ≤ C ↔ ∀ s ∈ Icc (0:ℝ) S,
      weight a s*|MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) s| ≤ C*epsilon q L n := by
  let D := actualDifference q L te n μ Φ
  have hc : ContinuousOn (fun s=>(D s).1.2.1) (Icc 0 S) := (continuous_paths hte hEnd hClosed hCoarse).1.fst.snd.fst
  change (epsilon q L n)⁻¹*(weightedNorm a S (fun s=>(D s).1.2.1):ℝ) ≤ C ↔ _
  rw [←div_eq_inv_mul,div_le_iff₀ hε,norm_le_iff hS ha hc]
  rfl

/-- Convert the actual auxiliary comparison into the two material
integrand bounds in (5.22), with the actual expanding size. -/
theorem comparison {q L Λ te S bound rateBound : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hε : 0 < epsilon q L n) (hB : 1 ≤ bound)
    (h : SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te S bound rateBound n μ Φ G) :
    let a := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    let P := fun i s=> actualParameters q L (μ i) n (Φ (Fin.last n) i) (time te (tau q L n) s)
    let EU := (errors (epsilon q L n) (components q L (1/4) Λ te S n μ Φ G a)).1
    0 ≤ EU ∧ ∀ s ∈ Icc (0:ℝ) S,
      let x := ‖(positionRatio q L n)⁻¹ • ((P 1 s).2.2-(P 0 s).2.2)‖
      let E := ‖P 1 s-P 0 s‖+coordinateMaximum q L (1/4) Λ μ n Φ G (time te (tau q L n) s)
      let H := (1+2*bound)*(epsilon q L n+(eta q L n)^2)*(1+EU)
      x ≤ 1 ∧ weight a s*E ≤ H ∧ weight a s*x ≤ H := by
  let a := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let v := components q L (1/4) Λ te S n μ Φ G a
  let EU := (errors (epsilon q L n) v).1
  have hEU : 0 ≤ EU := mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
  refine ⟨hEU,?_⟩
  intro s hs
  obtain ⟨hx,hE,hI,_⟩ := h.2.2.2.2.2 s hs
  have he : 0 ≤ (epsilon q L n+(eta q L n)^2)*(1+EU) :=
    mul_nonneg (add_nonneg hε.le (sq_nonneg _)) (add_nonneg zero_le_one hEU)
  refine ⟨hx,by simpa only [actualDifference,mul_assoc] using hE,?_⟩
  simpa only [actualDifference,Prod.snd_sub,EU,v,a,mul_assoc] using hI.trans (mul_le_mul_of_nonneg_right (by linarith only [hB] : bound ≤ 1+2*bound) he)

/-- The physical remote-drift margin follows on every sufficiently
large scale, before any receiver or original family has been selected. -/
theorem remote_margin {q δ : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) : ∀ᶠ L : ℝ in atTop, 136*h L^beta q < δ := by
  have hs : Tendsto (fun L:ℝ=>136*h L) atTop (𝓝 0) := by
    simpa only [h,mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (136:ℝ)
  filter_upwards [hs.eventually (gt_mem_nhds hδ),eventually_ge_atTop (0:ℝ)] with L hSmall hL
  have hh : h L ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (h_pos L).le hh (one_lt_beta hq).le) (by norm_num : (0:ℝ)≤136)).trans_lt hSmall

/-- The fixed physical-zero lifts supply their scaled query on this
same prefix. The transported macro carriers, actual fine patch size,
and quiet lift are obtained from the original finite Euler solutions. -/
theorem original_queries {q B δ rn CQ : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hCQ : 1 ≤ CQ) :
    ∃ Cscaled > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {ε η₀ T Cphase Cres : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ k : Fin (N+1), (k:ℕ)<N → 0 < T → T ≤ 1 →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (ψ : ℝ) (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ),
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun w => canonicalVelocity (Ω 1 w))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (centers (μ 1 k)) t ≤ d q L k*(rn/2)) →
    (∀ (j : Fin ((k:ℕ)+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) →
    (∃ φQ : ℝ → ℝ, QuietLift q L k (μ 0) φQ) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume:Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T (Ω 1) t+(R L j:Plane)) (δ*R L j) → μ 1 j i t y=0) ∧
    ScaledQueryData q L 0 (T/tau q L k) Cscaled (eventConstant (2*CQ)) k μ (Φ (Fin.last (k:ℕ))) ∧
    ∀ t ∈ Ioo (0:ℝ) T, ActualFinePatchSizeData q L (2*rn) t k Ω μ := by
  obtain ⟨Cscaled,hC,hQuery⟩ := OriginalScaledQueryAgreement.from_original
  obtain ⟨L₀,_,hPatch⟩ := OriginalFamilyFinePatchSizeHelper.exists_threshold hq hδ hδmax hrn hrnmax 0
  refine ⟨Cscaled,hC,?_⟩
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (Real.log (eventConstant (2*CQ))/(beta q+2))] with L hL₀ hExtra
  intro ε η₀ T Cphase Cres N hq₀ degrees hNum k hk hT₀ hT p u eQ eT hQ hTag hMatch ψ Φ
  dsimp only
  intro hMacro hBox hCore hPhase
  obtain ⟨hL,hSc,_,_,hMargin,_,_,_,_,hWidth,_⟩ := hNum
  obtain ⟨_,_,hSq⟩ := hQuery hq hL hSc hδ hδmax hrn hrnmax hMargin hWidth hCQ hExtra hk hT₀ hT p u eQ eT
    hQ hTag hMatch ψ hBox Φ hPhase
  have hCarrier := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  obtain ⟨hF,hΩ,h1,hTop,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT₀ hT hF hΩ h1 hTop
  have hτ := tau_pos q L k
  refine ⟨quiet_lift hQ hWidth k,?_,hSq (Fin.last (k:ℕ)) 0 (T/tau q L k) le_rfl (div_nonneg hT₀.le hτ.le)
    (by change 0+tau q L k*(T/tau q L k) ≤ T; rw [zero_add,mul_div_cancel₀ _ hτ.ne']),?_⟩
  · intro t ht j hj i
    change ∀ᵐ y ∂(volume:Measure Plane), y ∉ Metric.closedBall
      (TransportedCanonicalReference.reference T (eT ψ).vorticity t+(R L j:Plane)) (δ*R L j) → _ at ⊢
    rw [hRef t ht]
    exact hCarrier t ht j hj i
  · intro t ht
    exact (hPatch L hL₀).2 k hk.le p (u 0) eQ eT hQ hTag ψ ⟨ht.1,ht.2.trans_le hT⟩ _
      (hCarrier t (Ioo_subset_Icc_self ht)) (hBox t (Ioo_subset_Icc_self ht) k le_rfl)
      (hCore t (Ioo_subset_Icc_self ht))

/-- Use the same deeper donor witnesses for a shorter receiver interval. -/
theorem restrict_coverage {q L δ C K a b a₁ b₁ : ℝ} {N n : ℕ} {Ω : ℝ → Plane → ℝ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (ha : a ≤ a₁) (hb : b₁ ≤ b)
    (h : ActivatedCoverage q L δ C K a b N n Ω μ) : ActivatedCoverage q L δ C K a₁ b₁ N n Ω μ := by
  intro j hj
  obtain ⟨T,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,u,rot,hT,hT₁,hta,hsout,hS,hR,hC₀,hC,hA,hB,hEnd,hStage,hFull⟩ := h j hj
  exact ⟨T,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,u,rot,hT,hT₁,hta,hsout,hS,hR,hC₀,hC,
    hA.trans ha,hb.trans hB,hEnd,hStage,hFull⟩

/-- At every receiver prefix inside an outgoing stage, the adjacent
query is furnished by that particular donor, at its original native
time. This includes both endpoints and introduces no new phase. -/
theorem adjacent {q L δ C K T ta sout S E rn ap Rp Cp Cg Tplus Clocal U : ℝ} {N n : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState} {rot : Circle}
    (hT : T ≤ 1) (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hR : Rp ≤ 2) (hC₀ : 0 ≤ Clocal) (hC : Clocal ≤ C)
    (hEnd : time ta (tau q L (n+1)) sout+tau q L (n+1)*S ≤ T)
    (hStage : PhysicalStageEstimate T q L δ Tplus Clocal rn ap Rp Cp Cg K N n Ω μ u ta sout S E rot)
    (hU : U ≤ timeRatio q L n*S) :
    let te := time ta (tau q L (n+1)) sout
    time te (tau q L n) U ≤ te+tau q L (n+1)*S ∧
    ∀ s ∈ Icc (0:ℝ) U, PresectionReceiverTail.OutgoingAt q L δ C K (time te (tau q L n) s) N n Ω μ := by
  let τ := tau q L n
  let τD := tau q L (n+1)
  let te := time ta τD sout
  have hτ : 0 < τ := tau_pos _ _ _
  have hD : 0 < τD := tau_pos _ _ _
  have hTime : τ*U ≤ τD*S := by
    have h := mul_le_mul_of_nonneg_left hU hτ.le
    change τ*U ≤ τ*((τD/τ)*S) at h
    rwa [←mul_assoc,mul_div_cancel₀ _ hτ.ne'] at h
  refine ⟨add_le_add le_rfl hTime,?_⟩
  intro s hs
  let v := τ*s/τD
  have hElapsed : τ*s ≤ τD*S := (mul_le_mul_of_nonneg_left hs.2 hτ.le).trans hTime
  have hv : v ∈ Icc (0:ℝ) S :=
    ⟨div_nonneg (mul_nonneg hτ.le hs.1) hD.le,(div_le_iff₀ hD).2 ((mul_comm S τD) ▸ hElapsed)⟩
  refine ⟨T,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,v,u,rot,hT,hta,hsout,hR,hC₀,hC,hEnd,hv,?_,hStage.1,hStage.2.1⟩
  change te+τD*(τ*s/τD)=te+τ*s
  rw [mul_div_cancel₀ _ hD.ne']

end EulerLean.Patch.MaterialGrowthComparisonInputs
