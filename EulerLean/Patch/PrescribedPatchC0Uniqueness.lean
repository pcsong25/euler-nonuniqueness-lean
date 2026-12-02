import EulerLean.Patch.PrescribedPatchC0RelativeEnergy
import EulerLean.Patch.PrescribedPatchC0UniquenessRate

/-!
# Actual prescribed-patch uniqueness with spatial smoothness and closed C0 data

Two ORIGINAL canonical-plus-Jgrad_xP RLFs transport the SAME bounded
compact real datum. The exterior has smooth SPATIAL slices, CLOSED C0
of its ACTUAL gradient/Hessian and ONE compact scalar carrier. There is
no joint spacetime infinity or time-derivative assumption.

Actual transport derives every current norm, relative L2/flux path and
closed-time primitive. True Bochner FTC derives the energy law; actual
spatial work/CZ bounds give a family for EVERY finite real q>=3. Compact
time supplies a genuine energy comparison bound, and the unchanged
power optimization/Osgood proof forces energy zero from the DERIVED
zero initial primitive. Genuine relative L2 membership precedes raw
norm-zero conversion. Physical canonical curl then identifies the SAME
original densities at EVERY closed time and their canonical velocities
at EVERY spatial point.

No energy/rate/work bound, primitive, current norm/carrier/circulation,
path regularity, time jet or desired uniqueness is a public hypothesis.
The compact exterior can have nonzero curl; neither individual canonical
self velocity is assumed L2. Scope is auxiliary unit-time uniqueness of
actual given solutions, not main unforced Euler existence or a silent
replacement of any frozen named source contract.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedPatchC0Uniqueness
open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open scoped Topology ENNReal

theorem energy_eq_zero_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) 1,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume) :
    ∀t∈Icc (0 : ℝ) 1,PrescribedPatchEnergyGradient.energy ω₁ ω₂ t=0 := by
  obtain ⟨hF,hw,hPrim,A,C,W,hA,hC,_hW,hTW,hRate⟩ :=
    PrescribedPatchC0UniquenessRate.uniform_work_bound_of_flows hK hs hP hG hH
      hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  obtain ⟨_,_,_,hAC,_,hFTC⟩ := PrescribedPatchC0RelativeEnergy.energy_of_flows
    hK hs hG hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  have hEc : ContinuousOn (PrescribedPatchEnergyGradient.energy ω₁ ω₂) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t => (eLpNorm
      (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2) _
    simpa only [uIcc_of_le zero_le_one] using hAC.continuousOn
  obtain ⟨K₀,hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hEc
  have hK0 : 0≤K₀ := (norm_nonneg (PrescribedPatchEnergyGradient.energy ω₁ ω₂ 0)).trans
    (hK₀ 0 (by norm_num))
  let B : ℝ := 1+K₀+W^2
  have hB : 0<B := by dsimp only [B];positivity
  have hEB (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      0≤PrescribedPatchEnergyGradient.energy ω₁ ω₂ t ∧
        PrescribedPatchEnergyGradient.energy ω₁ ω₂ t≤B := by
    refine ⟨sq_nonneg _,?_⟩
    have hh : PrescribedPatchEnergyGradient.energy ω₁ ω₂ t≤K₀ :=
      (le_abs_self _).trans (hK₀ t ht)
    dsimp only [B]
    nlinarith [sq_nonneg W]
  apply PrescribedPatchUniqueness.zero_of_continuous_rate hB (by positivity : 0≤2*(C+A))
    (PrescribedPatchRelativeEnergy.continuous_work hF).continuousOn
    (fun t ht => (hFTC t ht).2) hEB
  intro t ht q hq
  let w := fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
  let N : ℝ := (eLpNorm w 2 volume).toReal
  let U : ℝ := (eLpNorm w ⊤ volume).toReal
  have hN : 0≤N := ENNReal.toReal_nonneg
  have hU : 0≤U := ENNReal.toReal_nonneg
  have hUB : U^2≤B := by
    have hh : U^2≤W^2 := pow_le_pow_left₀ hU (hTW t ht) 2
    dsimp only [B]
    nlinarith
  exact PrescribedPatchUniqueness.power_rate_of_split hN hU hA hC hq rfl (hEB t ht).2 hUB
    (hRate t ht q hq)

theorem density_eq_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) 1,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume) :
    ∀t∈Icc (0 : ℝ) 1,ω₁ t=ᵐ[volume]ω₂ t ∧ canonicalVelocity (ω₁ t)=canonicalVelocity (ω₂ t) := by
  have hZero := energy_eq_zero_of_flows hK hs hP hG hH
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  have hw := (PrescribedPatchC0Regularity.relative_strongLp_two hK hs hG
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc).1
  intro t ht
  have h₁1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  exact PrescribedPatchUniqueness.density_eq_of_energy_zero h₁1 h₁T h₂1 h₂T (hw.memLp t ht) (hZero t ht)

end EulerLean.Patch.PrescribedPatchC0Uniqueness
