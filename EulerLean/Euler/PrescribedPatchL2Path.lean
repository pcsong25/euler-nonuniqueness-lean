import EulerLean.Euler.PrescribedPatchWeakTransport
import EulerLean.Euler.NeutralCanonicalL2Stability

/-!
# Genuine global relative L2 paths from prescribed-exterior patch transport

Source PDF pp.86–87. Actual bounded L1 initial data and the two genuine
RLFs of canonical(omega_i)+V give strong density L1/L3 paths and conserved
norms. The actual smooth compact exterior supplies the remaining finite
speed bound. Compact initial support and the proved flow displacement
then DERIVE one common coarse carrier before every physical time. Actual
MP Casimirs DERIVE the common signed circulation.

The homogeneous neutral stability theorem consequently supplies a true
global strong L2 path of the SAME two canonical self-velocity DIFFERENCE,
through both closed-time endpoints. Actual canonical joint regularity
also gives its genuine spacetime AE measurability. Neither individual
self velocity is required to be globally L2.

No density continuity, current support, circulation conservation, field
measurability, speed or velocity-L2 path is supplied to the final theorem.
No global curl-free condition is imposed on the compact exterior. This
is an application to actual given flows; it constructs no active-patch
flow and assumes no projected PDE or energy law. Joint correction/time
integrability is the next separate application of this actual L2 path.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchL2Path
open Set Filter MeasureTheory PrescribedPatchWeakTransport
open scoped ENNReal Topology

/-- All class and drift regularity is derived from actual transport and the compact field. -/
theorem regularity_of_flow {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    StrongLpPath ω 1 le_rfl volume ∧ StrongLpPath ω 3 (by norm_num) volume ∧
      AEStronglyMeasurable (fun z : ℝ × Plane => canonicalVelocity (ω z.1) z.2)
        WeakEquation.spacetimeVolume ∧
      AEStronglyMeasurable (Function.uncurry (drift ω V)) WeakEquation.spacetimeVolume ∧
      ∃ U : ℝ, 0 ≤ U ∧ ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖drift ω V z.1 z.2‖ ≤ U := by
  have h3 : MemLp ν 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hTop (by norm_num : (1 : ℝ) ≤ 3)
  have hω1 : StrongLpPath ω 1 le_rfl volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_one hflow.on_unit htransport h1⟩
  have hω3 : StrongLpPath ω 3 (by norm_num) volume :=
    ⟨fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht).1,
      Flow.RegularFlowStrongTransport.continuous_toLp_three hflow.on_unit htransport h1 hTop⟩
  have hCurrentTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht).1
  have hcanon := aestronglyMeasurable_canonicalVelocity_spacetime hω1 hω3 hCurrentTop
  have hcanonB : ∀ᵐ z ∂WeakEquation.spacetimeVolume,
      ‖canonicalVelocity (ω z.1) z.2‖ ≤ canonicalVelocityBoundConstant 3 *
        ((eLpNorm ν 1 volume).toReal + (eLpNorm ν 3 volume).toReal) := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
    apply Flow.ae_spacetime_bound_of_ae_slices (u := fun t x => canonicalVelocity (ω t) x) hcanon
    intro t ht
    have hN1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
    have hN3 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht
    have h3eq : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
    exact Filter.Eventually.of_forall fun x => norm_canonicalVelocity_le_of_norms_le
      (by norm_num : (2 : ℝ) < 3) hN1.1 (by simpa only [h3eq] using hN3.1)
      (by rw [h3eq,hN1.2,hN3.2]) x
  obtain ⟨B,hB⟩ := hcV.exists_bound_of_continuous hV.continuous
  have hB0 : 0 ≤ B := (norm_nonneg (V (0,0))).trans (hB (0,0))
  have hU0 : 0 ≤ canonicalVelocityBoundConstant 3 *
      ((eLpNorm ν 1 volume).toReal + (eLpNorm ν 3 volume).toReal) + B :=
    add_nonneg (mul_nonneg (canonicalVelocityBoundConstant_pos 3).le
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hB0
  refine ⟨hω1,hω3,hcanon,hcanon.add hV.continuous.aestronglyMeasurable,
    _,hU0,?_⟩
  filter_upwards [hcanonB] with z hz
  exact (norm_add_le _ _).trans (add_le_add hz (hB z))

/-- Actual flow displacement and MP change of variables give the coarse carrier and signed circulation. -/
theorem support_and_circulation {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ} (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hc : HasCompactSupport ν) {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u z.1 z.2‖ ≤ U) :
    (∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, ω t x) = ∫ x, ν x := by
  obtain ⟨R,hR,hsub⟩ := hc.isCompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Plane)
  have hinit : ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : Plane) R → ν x = 0 := by
    filter_upwards [] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun hh => hx (hsub hh))
  have hspeed' := hspeed
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hspeed'
  have hsup := hflow.common_support_of_spacetime_ae_bound htransport hU hspeed' hinit
  refine ⟨⟨R+U,add_pos_of_pos_of_nonneg hR hU,?_⟩,?_⟩
  · intro t ht
    filter_upwards [hsup t ht] with x hx hout
    exact hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  · intro t ht
    exact (Invariants.casimirs_at_every_time hflow htransport (fun r : ℝ => r)
      (memLp_one_iff_integrable.mp h1) t ht).2

/-- The actual SAME initial datum gives a genuine strong global L2 relative self-velocity path. -/
theorem relative_strongLp_two {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁)
    (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x - canonicalVelocity (ω₂ t) x)
      2 (by norm_num) volume ∧
      AEStronglyMeasurable (fun z : ℝ × Plane => canonicalVelocity (ω₁ z.1) z.2 -
        canonicalVelocity (ω₂ z.1) z.2) WeakEquation.spacetimeVolume ∧
      (∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₁ t x = 0) ∧
        (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₂ t x = 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, ω₁ t x) = ∫ x, ω₂ t x := by
  obtain ⟨hω₁1,hω₁3,hm₁,hu₁,U₁,hU₁,hspeed₁⟩ := regularity_of_flow hflow₁ htransport₁ h1 hTop hV hcV
  obtain ⟨hω₂1,hω₂3,hm₂,hu₂,U₂,hU₂,hspeed₂⟩ := regularity_of_flow hflow₂ htransport₂ h1 hTop hV hcV
  obtain ⟨⟨R₁,hR₁,hs₁⟩,hcir₁⟩ := support_and_circulation hflow₁ htransport₁ h1 hc hU₁ hspeed₁
  obtain ⟨⟨R₂,hR₂,hs₂⟩,hcir₂⟩ := support_and_circulation hflow₂ htransport₂ h1 hc hU₂ hspeed₂
  have hmass (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ x, ω₁ t x) = ∫ x, ω₂ t x :=
    (hcir₁ t ht).trans (hcir₂ t ht).symm
  have hS₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) (max R₁ R₂) → ω₁ t x = 0 := by
    filter_upwards [hs₁ t ht] with x hx hout
    exact hx (fun hin => hout (Metric.closedBall_subset_closedBall (le_max_left _ _) hin))
  have hS₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) (max R₁ R₂) → ω₂ t x = 0 := by
    filter_upwards [hs₂ t ht] with x hx hout
    exact hx (fun hin => hout (Metric.closedBall_subset_closedBall (le_max_right _ _) hin))
  refine ⟨?_,hm₁.sub hm₂,⟨max R₁ R₂,hR₁.trans_le (le_max_left _ _),
    fun t ht => ⟨hS₁ t ht,hS₂ t ht⟩⟩,hmass⟩
  exact NeutralCanonicalL2Stability.relative_strongLp_two (by norm_num : (2 : ℝ) < 3)
    hω₁1 (by simpa only [ENNReal.ofReal_ofNat] using hω₁3)
    hω₂1 (by simpa only [ENNReal.ofReal_ofNat] using hω₂3) hmass hS₁ hS₂

end EulerLean.Euler.PrescribedPatchL2Path
