import EulerLean.Euler.PrescribedPatchFlux
import EulerLean.Patch.SpaceTimeScalarTransport

/-!
# Genuine endpoint moment FTC for the actual relative vorticity flux

Source PDF86–87, the temporal primitive needed to recover the actual
relative-velocity L2 equation. Initial L1/top membership and exact MP
transport give genuine conserved finite bounds. The canonical kernel
estimate plus the actual compact exterior therefore supplies a true
EVERY-time/EVERY-point speed bound. No such bound is assumed.

Applying the already proved material FTC to the actual time-independent
smooth scalar gives scalar-rate time L1, tested spatial L1, and the exact
moment identity through BOTH closed endpoints. The relative theorem
first proves EACH spatial flux term integrable, identifies their literal
difference with the actual normalized relative flux, proves temporal L1,
and cancels the SAME initial moment. Interval integral subtraction occurs
only after genuine integrability on every physical prefix is established.

This is an application to the SAME actual two flows and density
representatives. No weak transport, moment time derivative, endpoint
identity, current support, speed, relative L2 or desired evolution law is
an input. Recovering the vector L2 primitive, energy testing and Osgood
uniqueness remain separate obligations. Physical scope is [0,1].
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchMoments
open Set Filter MeasureTheory PrescribedPatchWeakTransport
open scoped ENNReal Topology

theorem pointwise_speed {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    ∃ U : ℝ, 0≤U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖drift ω V t x‖≤U := by
  have h3 : MemLp ν 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hTop (by norm_num : (1 : ℝ)≤3)
  obtain ⟨B,hB⟩ := hcV.exists_bound_of_continuous hV.continuous
  let U := canonicalVelocityBoundConstant 3 *
    ((eLpNorm ν 1 volume).toReal+(eLpNorm ν 3 volume).toReal)+B
  have hB0 : 0≤B := (norm_nonneg (V (0,0))).trans (hB (0,0))
  refine ⟨U,add_nonneg (mul_nonneg (canonicalVelocityBoundConstant_pos 3).le
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hB0,?_⟩
  intro t ht x
  have hN1 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
  have hN3 := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h3 t ht
  have hq : ENNReal.ofReal (3 : ℝ)=3 := by norm_num
  have hcan := norm_canonicalVelocity_le_of_norms_le (by norm_num : (2 : ℝ)<3)
    hN1.1 (by simpa only [hq] using hN3.1) (by rw [hq,hN1.2,hN3.2]) x
  exact (norm_add_le _ _).trans (add_le_add hcan (hB (t,x)))

theorem scalar_moment {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω : AEStronglyMeasurable (Function.uncurry ω) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Integrable (fun t => ∫ x, ω t x * fderiv ℝ ψ x (drift ω V t x)) Patch.TransportMoment.timeMeasure ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => ω t x * ψ x) volume ∧
        (∫ x, ω t x * ψ x) = (∫ x, ν x * ψ x)+
          ∫ s in 0..t, ∫ x, ω s x * fderiv ℝ ψ x (drift ω V s x) := by
  let Ψ : ℝ × Plane → ℝ := fun z => ψ z.2
  have hΨ : ContDiff ℝ 1 Ψ := (hψ.comp contDiff_snd).of_le (by simp)
  have hD (z : ℝ × Plane) (v : ℝ × Plane) : fderiv ℝ Ψ z v = fderiv ℝ ψ z.2 v.2 := by
    exact congrArg (fun L : (ℝ × Plane) →L[ℝ] ℝ => L v)
      ((hψ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  have hr : Patch.SpaceTimeScalarTransport.rate Ψ ω (drift ω V) =
      fun t => ∫ x, ω t x * fderiv ℝ ψ x (drift ω V t x) := by
    funext t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Patch.SpaceTimeScalarTransport.materialDensity,
      Patch.SpaceTimeScalarTransport.differentialDensity,Patch.SpaceTimeScalarTransport.materialDirection,hD]
  obtain ⟨U,hU,hspeed⟩ := pointwise_speed hflow htransport h1 hTop hV hcV
  have hu := (PrescribedPatchL2Path.regularity_of_flow hflow htransport h1 hTop hV hcV).2.2.2.1
  have hm := Patch.SpaceTimeScalarTransport.moment_transport hΨ hflow htransport
    (memLp_one_iff_integrable.mp h1) hc hω hu hU hspeed
  refine ⟨by simpa only [hr] using hm.2.2.1,?_⟩
  intro t ht
  simpa only [Patch.SpaceTimeScalarTransport.moment,Ψ,hr] using hm.2.2.2.2.2 t ht

theorem spatial_rate_integrable {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => ω t x * fderiv ℝ ψ x (drift ω V t x)) volume := by
  have hm := (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht).1
  obtain ⟨U,_,hU⟩ := pointwise_speed hflow htransport h1 hTop hV hcV
  have hum : AEStronglyMeasurable (drift ω V t) volume :=
    (aestronglyMeasurable_canonicalVelocity hm.aestronglyMeasurable).add
      (hV.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hu : MemLp (drift ω V t) ⊤ volume := memLp_top_of_bound hum U (Eventually.of_forall (hU t ht))
  have hD : MemLp (fderiv ℝ ψ) ⊤ volume :=
    (hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcψ.fderiv ℝ)
  have hA : MemLp (fun x => fderiv ℝ ψ x (drift ω V t x)) ⊤ volume :=
    (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin ⊤ hD hu
  exact hm.integrable_mul hA

theorem relative_moment {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun t => ∫ x, fderiv ℝ ψ x
      (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun y => V (t,y)) x))
        Patch.TransportMoment.timeMeasure ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => (ω₁ t x-ω₂ t x)*ψ x) volume ∧
        (∫ x, (ω₁ t x-ω₂ t x)*ψ x) = ∫ s in 0..t, ∫ x, fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s) (fun y => V (s,y)) x) := by
  let r₁ := fun t => ∫ x, ω₁ t x * fderiv ℝ ψ x (drift ω₁ V t x)
  let r₂ := fun t => ∫ x, ω₂ t x * fderiv ℝ ψ x (drift ω₂ V t x)
  let g := fun t => ∫ x, fderiv ℝ ψ x
    (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun y => V (t,y)) x)
  have hA := scalar_moment hflow₁ htransport₁ h1 hTop hc hω₁ hV hcV hψ
  have hB := scalar_moment hflow₂ htransport₂ h1 hTop hc hω₂ hV hcV hψ
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t = r₁ t-r₂ t := by
    have hflux (x : Plane) : fderiv ℝ ψ x
        (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun y => V (t,y)) x) =
        ω₁ t x * fderiv ℝ ψ x (drift ω₁ V t x)-ω₂ t x*fderiv ℝ ψ x (drift ω₂ V t x) := by
      simp only [RelativeCorrectedCurl.transportFlux,drift,map_add,map_sub,map_smul,smul_eq_mul]
      ring
    dsimp only [g,r₁,r₂]
    simp_rw [hflux]
    exact integral_sub (spatial_rate_integrable hflow₁ htransport₁ h1 hTop hV hcV hψ hcψ ht)
      (spatial_rate_integrable hflow₂ htransport₂ h1 hTop hV hcV hψ hcψ ht)
  refine ⟨(hA.1.sub hB.1).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (he t ht).symm
  · intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hI₁ : IntervalIntegrable r₁ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hA.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hI₂ : IntervalIntegrable r₂ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hB.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hdiff : (fun x => (ω₁ t x-ω₂ t x)*ψ x) =
        (fun x => ω₁ t x*ψ x-ω₂ t x*ψ x) := by funext x; ring
    rw [hdiff]
    refine ⟨(hA.2 t ht).1.sub (hB.2 t ht).1,?_⟩
    calc
      _ = (∫ x, ω₁ t x*ψ x)-(∫ x, ω₂ t x*ψ x) :=
        integral_sub (hA.2 t ht).1 (hB.2 t ht).1
      _ = ((∫ x, ν x*ψ x)+∫ s in 0..t, r₁ s)-((∫ x, ν x*ψ x)+∫ s in 0..t, r₂ s) :=
        congrArg₂ Sub.sub (hA.2 t ht).2 (hB.2 t ht).2
      _ = ∫ s in 0..t, r₁ s-r₂ s := by rw [intervalIntegral.integral_sub hI₁ hI₂]; ring
      _ = _ := intervalIntegral.integral_congr (fun s hs =>
        (he s (uIcc_subset_Icc ⟨le_rfl,zero_le_one⟩ ht hs)).symm)

end EulerLean.Euler.PrescribedPatchMoments
