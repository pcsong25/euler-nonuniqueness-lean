import EulerLean.Patch.CompactStreamVorticityC0Path
import EulerLean.Euler.PrescribedPatchMoments

/-!
# Actual prescribed-patch regularity with a closed C0 compact exterior

The exterior is literally V=J grad_x P. Its ACTUAL spatial derivative
of P is jointly continuous on the CLOSED physical slab, and P has ONE
common compact spatial carrier. These data derive genuine exterior
measurability, uniform pointwise speed and a strong top-norm path.
There are no time derivatives or joint spacetime smoothness assumptions.

The given actual RLFs transport bounded L1 compact initial data. Their
true conserved norms and strong density paths derive the original drift
regularity, common coarse carriers, equal circulation, global RELATIVE
L2 path, true relative-flux L2 path and scalar moment FTC. Neither
individual canonical velocity is assumed globally L2. The compact
exterior may have nonzero curl; the original normalized flux is retained.
This is auxiliary prescribed-exterior analysis, not a main Euler or
nonlinear flow-existence assertion. Frozen source contracts are unchanged.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedPatchC0Regularity

open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open scoped Topology ENNReal

theorem field_data {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContinuousOn (StreamTestDerivatives.streamTest P) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      AEStronglyMeasurable (StreamTestDerivatives.streamTest P) WeakEquation.spacetimeVolume ∧
      StrongLpPath (Function.curry (StreamTestDerivatives.streamTest P)) ⊤ le_top volume ∧
      ∃B≥0,∀t∈Icc (0 : ℝ) 1,∀x,‖StreamTestDerivatives.streamTest P (t,x)‖≤B := by
  have hV := CompactStreamVorticityC0Path.continuous_field hG
  have hm : AEStronglyMeasurable (StreamTestDerivatives.streamTest P) WeakEquation.spacetimeVolume :=
    (hV.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)
  obtain ⟨hTop,hC⟩ := CompactStreamVorticityC0Path.field_paths hK hs hG ⊤
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hV.mono (prod_mono subset_rfl (subset_univ K)))
  refine ⟨hV,hm,⟨hTop,hC⟩,max B 0,le_max_right _ _,?_⟩
  intro t ht x
  by_cases hx : x∈K
  · exact (hB (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
  · rw [(CompactStreamVorticityC0Path.zero_outside hK.isClosed hs ht hx).2]
    simpa only [norm_zero] using (le_max_right B (0 : ℝ))

/-- The original flow and transport derive all density paths and drift bounds. -/
theorem regularity_of_flow {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω (StreamTestDerivatives.streamTest P)) X Y)
    (htransport : Flow.ExactTransport ω ν X) (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) :
    StrongLpPath ω 1 le_rfl volume ∧ StrongLpPath ω 3 (by norm_num) volume ∧
      AEStronglyMeasurable (fun z : ℝ × Plane => canonicalVelocity (ω z.1) z.2)
        WeakEquation.spacetimeVolume ∧
      AEStronglyMeasurable (Function.uncurry (drift ω (StreamTestDerivatives.streamTest P)))
        WeakEquation.spacetimeVolume ∧
      ∃U≥0,(∀t∈Icc (0 : ℝ) 1,∀x,‖drift ω (StreamTestDerivatives.streamTest P) t x‖≤U) ∧
        ∀ᵐz∂WeakEquation.spacetimeVolume,‖drift ω (StreamTestDerivatives.streamTest P) z.1 z.2‖≤U := by
  have h3 : MemLp ν 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hTop (by norm_num : (1 : ℝ)≤3)
  have hω1 : StrongLpPath ω 1 le_rfl volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_one hflow.on_unit htransport h1⟩
  have hω3 : StrongLpPath ω 3 (by norm_num) volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_three hflow.on_unit htransport h1 hTop⟩
  have hCurrentTop (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : MemLp (ω t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht).1
  have hcanon := aestronglyMeasurable_canonicalVelocity_spacetime hω1 hω3 hCurrentTop
  obtain ⟨_,hVm,_,B,hB,hVB⟩ := field_data hK hs hG
  let U := canonicalVelocityBoundConstant 3 *
    ((eLpNorm ν 1 volume).toReal+(eLpNorm ν 3 volume).toReal)+B
  have hU : 0≤U := add_nonneg (mul_nonneg (canonicalVelocityBoundConstant_pos 3).le
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hB
  have hspeed (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) (x : Plane) :
      ‖drift ω (StreamTestDerivatives.streamTest P) t x‖≤U := by
    have hN1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
    have hN3 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht
    have hq : ENNReal.ofReal (3 : ℝ)=3 := by norm_num
    have hcan := norm_canonicalVelocity_le_of_norms_le (by norm_num : (2 : ℝ)<3)
      hN1.1 (by simpa only [hq] using hN3.1) (by rw [hq,hN1.2,hN3.2]) x
    exact (norm_add_le _ _).trans (add_le_add hcan (hVB t ht x))
  have hum := hcanon.add hVm
  refine ⟨hω1,hω3,hcanon,hum,U,hU,hspeed,?_⟩
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  apply Flow.ae_spacetime_bound_of_ae_slices hum
  intro t ht
  exact Eventually.of_forall (hspeed t ht)

/-- Equal actual initial data give a genuine global relative L2 path. -/
theorem relative_strongLp_two {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν) :
    StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
      2 (by norm_num) volume ∧
      AEStronglyMeasurable (fun z : ℝ × Plane => canonicalVelocity (ω₁ z.1) z.2-
        canonicalVelocity (ω₂ z.1) z.2) WeakEquation.spacetimeVolume ∧
      (∃R>0,∀t∈Icc (0 : ℝ) 1,
        (∀ᵐx∂volume,x∉Metric.closedBall (0 : Plane) R → ω₁ t x=0) ∧
        (∀ᵐx∂volume,x∉Metric.closedBall (0 : Plane) R → ω₂ t x=0)) ∧
      ∀t∈Icc (0 : ℝ) 1,(∫x,ω₁ t x)=(∫x,ω₂ t x) := by
  obtain ⟨h₁1,h₁3,hm₁,_,U₁,hU₁,_,hspeed₁⟩ :=
    regularity_of_flow hK hs hG hflow₁ htransport₁ h1 hTop
  obtain ⟨h₂1,h₂3,hm₂,_,U₂,hU₂,_,hspeed₂⟩ :=
    regularity_of_flow hK hs hG hflow₂ htransport₂ h1 hTop
  obtain ⟨⟨R₁,hR₁,hs₁⟩,hcir₁⟩ :=
    PrescribedPatchL2Path.support_and_circulation hflow₁ htransport₁ h1 hc hU₁ hspeed₁
  obtain ⟨⟨R₂,hR₂,hs₂⟩,hcir₂⟩ :=
    PrescribedPatchL2Path.support_and_circulation hflow₂ htransport₂ h1 hc hU₂ hspeed₂
  have hmass (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : (∫x,ω₁ t x)=(∫x,ω₂ t x) :=
    (hcir₁ t ht).trans (hcir₂ t ht).symm
  have hS₁ (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      ∀ᵐx∂volume,x∉Metric.closedBall (0 : Plane) (max R₁ R₂) → ω₁ t x=0 := by
    filter_upwards [hs₁ t ht] with x hx hout
    exact hx (fun hin => hout (Metric.closedBall_subset_closedBall (le_max_left _ _) hin))
  have hS₂ (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      ∀ᵐx∂volume,x∉Metric.closedBall (0 : Plane) (max R₁ R₂) → ω₂ t x=0 := by
    filter_upwards [hs₂ t ht] with x hx hout
    exact hx (fun hin => hout (Metric.closedBall_subset_closedBall (le_max_right _ _) hin))
  refine ⟨?_,hm₁.sub hm₂,⟨max R₁ R₂,hR₁.trans_le (le_max_left _ _),
    fun t ht => ⟨hS₁ t ht,hS₂ t ht⟩⟩,hmass⟩
  exact NeutralCanonicalL2Stability.relative_strongLp_two (by norm_num : (2 : ℝ)<3)
    h₁1 (by simpa only [ENNReal.ofReal_ofNat] using h₁3)
    h₂1 (by simpa only [ENNReal.ofReal_ofNat] using h₂3) hmass hS₁ hS₂

/-- True Holder multiplication derives the original relative-flux L2 path. -/
theorem flux_regularity {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) :
    StrongLpPath (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t)
      (fun x => StreamTestDerivatives.streamTest P (t,x))) 2 (by norm_num) volume := by
  obtain ⟨h₁1,h₁3,_⟩ := regularity_of_flow hK hs hG hflow₁ htransport₁ h1 hTop
  obtain ⟨h₂1,h₂3,_⟩ := regularity_of_flow hK hs hG hflow₂ htransport₂ h1 hTop
  have h₁q : StrongLpPath ω₁ (ENNReal.ofReal (3 : ℝ)) (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₁3
  have h₂q : StrongLpPath ω₂ (ENNReal.ofReal (3 : ℝ)) (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₂3
  have h₁2 : StrongLpPath ω₁ 2 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₁1.interpolate_one (by norm_num : (1 : ℝ)<2)
      (by norm_num : (2 : ℝ)≤3) h₁q
  have h₂2 : StrongLpPath ω₂ 2 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₂1.interpolate_one (by norm_num : (1 : ℝ)<2)
      (by norm_num : (2 : ℝ)≤3) h₂q
  have hc₁ := isCanonicalVelocity_of_memLp_one_top h₁1.memLp
    (fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1)
  have hc₂ := isCanonicalVelocity_of_memLp_one_top h₂1.memLp
    (fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1)
  have hu₁ := UniformCanonicalTopConvergence.strong_top (by norm_num : (2 : ℝ)<3) h₁1 h₁q hc₁
  have hu₂ := UniformCanonicalTopConvergence.strong_top (by norm_num : (2 : ℝ)<3) h₂1 h₂q hc₂
  have hV := (field_data hK hs hG).2.2.1
  exact PrescribedPatchFlux.add_path
    (PrescribedPatchFlux.smul_path (NeutralCanonicalL2Stability.sub_path h₁2 h₂2)
      (PrescribedPatchFlux.add_path hu₁ hV))
    (PrescribedPatchFlux.smul_path h₂2 (PrescribedPatchFlux.sub_path hu₁ hu₂))

/-- The actual time-independent test has a genuine endpoint moment FTC. -/
theorem scalar_moment {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω (StreamTestDerivatives.streamTest P)) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Integrable (fun t => ∫x,ω t x*fderiv ℝ ψ x
      (drift ω (StreamTestDerivatives.streamTest P) t x)) TransportMoment.timeMeasure ∧
      ∀t∈Icc (0 : ℝ) 1,Integrable (fun x => ω t x*ψ x) volume ∧
        (∫x,ω t x*ψ x)=(∫x,ν x*ψ x)+
          ∫s in 0..t,∫x,ω s x*fderiv ℝ ψ x (drift ω (StreamTestDerivatives.streamTest P) s x) := by
  let Ψ : ℝ × Plane → ℝ := fun z => ψ z.2
  have hΨ : ContDiff ℝ 1 Ψ := (hψ.comp contDiff_snd).of_le (by simp)
  have hD (z : ℝ × Plane) (v : ℝ × Plane) : fderiv ℝ Ψ z v=fderiv ℝ ψ z.2 v.2 := by
    exact congrArg (fun L : (ℝ × Plane) →L[ℝ] ℝ => L v)
      ((hψ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  have hr : SpaceTimeScalarTransport.rate Ψ ω (drift ω (StreamTestDerivatives.streamTest P))=
      fun t => ∫x,ω t x*fderiv ℝ ψ x (drift ω (StreamTestDerivatives.streamTest P) t x) := by
    funext t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [SpaceTimeScalarTransport.materialDensity,SpaceTimeScalarTransport.differentialDensity,
      SpaceTimeScalarTransport.materialDirection,hD]
  obtain ⟨_,_,_,hu,U,hU,hspeed,_⟩ := regularity_of_flow hK hs hG hflow htransport h1 hTop
  have hm := SpaceTimeScalarTransport.moment_transport hΨ hflow htransport
    (memLp_one_iff_integrable.mp h1) hc hω hu hU hspeed
  refine ⟨by simpa only [hr] using hm.2.2.1,?_⟩
  intro t ht
  simpa only [SpaceTimeScalarTransport.moment,Ψ,hr] using hm.2.2.2.2.2 t ht

/-- Each tested spatial flux row is absolutely integrable before subtraction. -/
theorem spatial_rate_integrable {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω (StreamTestDerivatives.streamTest P)) X Y)
    (htransport : Flow.ExactTransport ω ν X) (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    Integrable (fun x => ω t x*fderiv ℝ ψ x
      (drift ω (StreamTestDerivatives.streamTest P) t x)) volume := by
  have hm := (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht).1
  obtain ⟨_,_,_,_,U,_,hU,_⟩ := regularity_of_flow hK hs hG hflow htransport h1 hTop
  have hV : Continuous (fun x => StreamTestDerivatives.streamTest P (t,x)) :=
    (field_data hK hs hG).1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)
  have hum : AEStronglyMeasurable (drift ω (StreamTestDerivatives.streamTest P) t) volume :=
    (aestronglyMeasurable_canonicalVelocity hm.aestronglyMeasurable).add hV.aestronglyMeasurable
  have hu : MemLp (drift ω (StreamTestDerivatives.streamTest P) t) ⊤ volume :=
    memLp_top_of_bound hum U (Eventually.of_forall (hU t ht))
  have hD : MemLp (fderiv ℝ ψ) ⊤ volume :=
    (hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcψ.fderiv ℝ)
  have hA : MemLp (fun x => fderiv ℝ ψ x (drift ω (StreamTestDerivatives.streamTest P) t x)) ⊤ volume :=
    (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin ⊤ hD hu
  exact hm.integrable_mul hA

/-- SAME initial moments cancel only after both actual tested rows and time rates are L1. -/
theorem relative_moment {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun t => ∫x,fderiv ℝ ψ x (RelativeCorrectedCurl.transportFlux
      (ω₁ t) (ω₂ t) (fun y => StreamTestDerivatives.streamTest P (t,y)) x)) TransportMoment.timeMeasure ∧
      ∀t∈Icc (0 : ℝ) 1,Integrable (fun x => (ω₁ t x-ω₂ t x)*ψ x) volume ∧
        (∫x,(ω₁ t x-ω₂ t x)*ψ x)=∫s in 0..t,∫x,fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s)
            (fun y => StreamTestDerivatives.streamTest P (s,y)) x) := by
  let V := StreamTestDerivatives.streamTest P
  let r₁ := fun t => ∫x,ω₁ t x*fderiv ℝ ψ x (drift ω₁ V t x)
  let r₂ := fun t => ∫x,ω₂ t x*fderiv ℝ ψ x (drift ω₂ V t x)
  let g := fun t => ∫x,fderiv ℝ ψ x (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun y => V (t,y)) x)
  have hA := scalar_moment hK hs hG hflow₁ htransport₁ h1 hTop hc hω₁ hψ
  have hB := scalar_moment hK hs hG hflow₂ htransport₂ h1 hTop hc hω₂ hψ
  have he (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : g t=r₁ t-r₂ t := by
    have hflux (x : Plane) : fderiv ℝ ψ x
        (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun y => V (t,y)) x)=
        ω₁ t x*fderiv ℝ ψ x (drift ω₁ V t x)-ω₂ t x*fderiv ℝ ψ x (drift ω₂ V t x) := by
      simp only [RelativeCorrectedCurl.transportFlux,drift,map_add,map_sub,map_smul,smul_eq_mul]
      ring
    dsimp only [g,r₁,r₂]
    simp_rw [hflux]
    exact integral_sub (spatial_rate_integrable hK hs hG hflow₁ htransport₁ h1 hTop hψ hcψ ht)
      (spatial_rate_integrable hK hs hG hflow₂ htransport₂ h1 hTop hψ hcψ ht)
  refine ⟨(hA.1.sub hB.1).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (he t ht).symm
  · intro t ht
    have hsub : Icc (0 : ℝ) t⊆Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hI₁ : IntervalIntegrable r₁ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hA.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hI₂ : IntervalIntegrable r₂ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hB.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hdiff : (fun x => (ω₁ t x-ω₂ t x)*ψ x)=(fun x => ω₁ t x*ψ x-ω₂ t x*ψ x) := by
      funext x;ring
    rw [hdiff]
    refine ⟨(hA.2 t ht).1.sub (hB.2 t ht).1,?_⟩
    calc
      _ = (∫x,ω₁ t x*ψ x)-(∫x,ω₂ t x*ψ x) := integral_sub (hA.2 t ht).1 (hB.2 t ht).1
      _ = ((∫x,ν x*ψ x)+∫s in 0..t,r₁ s)-((∫x,ν x*ψ x)+∫s in 0..t,r₂ s) :=
        congrArg₂ Sub.sub (hA.2 t ht).2 (hB.2 t ht).2
      _ = ∫s in 0..t,r₁ s-r₂ s := by rw [intervalIntegral.integral_sub hI₁ hI₂];ring
      _ = _ := intervalIntegral.integral_congr (fun s hs =>
        (he s (uIcc_subset_Icc ⟨le_rfl,zero_le_one⟩ ht hs)).symm)

end EulerLean.Patch.PrescribedPatchC0Regularity
