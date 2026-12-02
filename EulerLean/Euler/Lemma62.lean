import EulerLean.Euler.GlobalBoundedEulerUnitIdentification

/-!
# Lemma 6.2, global bounded Euler solutions and their analytic bounds

A compactly supported bounded datum fixes one canonical forward history.
For that same history every admissible q, norm bound and support radius
give (6.3) on the closed unit interval. Equation (6.4) is expressed by
its full unforced momentum equation and the four actual double Riesz
transforms of the coordinate products of the same velocity.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.Lemma62
open Set MeasureTheory BoundedEulerCanonicalWindow BoundedEulerGlobalFields
open GlobalBoundedEulerSolution GlobalBoundedEulerUnitIdentification CompactLabelTransport
open scoped ENNReal

def normPath {F : Type*} [NormedAddCommGroup F] (r : ℝ≥0∞) (u : ℝ → Plane → F) (t : ℝ) : ℝ :=
  (eLpNorm (u t) r volume).toReal

def timeMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

def RieszPressure (u : Plane → Plane) (P : Plane → ℝ) : Prop :=
  ∃ h : MemLp u 4 volume, P =ᵐ[volume] fun x => ∑ i : Fin 2, ∑ j : Fin 2,
    RieszGradientL2.riesz i j
      ((CanonicalL3Pressure.memLp_product_two h i j).toLp (CanonicalL3Pressure.product u i j)) x

structure AnalyticBounds (q M R : ℝ) (g : ℝ → Slice)
    (J : ℝ → Plane → (Plane →L[ℝ] Plane)) : Prop where
  measurable_gradient : StronglyMeasurable (Function.uncurry J)
  time_velocity : MemLp (normPath 6 (fun t => (g t).velocity)) ⊤ timeMeasure
  time_gradient : MemLp (normPath (ENNReal.ofReal q) J) ⊤ timeMeasure
  time_pressure : MemLp (normPath 3 (fun t => (g t).pressure)) ⊤ timeMeasure
  mixed_norm_bound :
    (eLpNorm (normPath 6 (fun t => (g t).velocity)) ⊤ timeMeasure).toReal +
    (eLpNorm (normPath (ENNReal.ofReal q) J) ⊤ timeMeasure).toReal +
    (eLpNorm (normPath 3 (fun t => (g t).pressure)) ⊤ timeMeasure).toReal ≤
      BoundedEulerUnitAnalytic.analyticBound q M R
  at_time : ∀ t ∈ Icc (0 : ℝ) 1,
    (∀ x, ‖(g t).velocity x‖ ≤ speed q M) ∧
    tsupport (g t).vorticity ⊆ Metric.ball (0 : Plane) (R + speed q M) ∧
    MemLp (g t).velocity 6 volume ∧ CanonicalWeakGradient.IsWeakJacobian (g t).velocity (J t) ∧
    MemLp (J t) (ENNReal.ofReal q) volume ∧ MemLp (g t).pressure 3 volume ∧
    RieszPressure (g t).velocity (g t).pressure

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

theorem analytic (A : Family p hp f) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) {q M R : ℝ} (hq : 2 < q) (hR : 0 ≤ R)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → f x = 0)
    (hM : (eLpNorm f 1 volume).toReal + (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ J, AnalyticBounds q M R (global A) J := by
  obtain ⟨X, hX, P, hP, J, hF, _, _, _, _, hJ, _, h6, hqJ, h3, hbound, htime, hRiesz⟩ :=
    BoundedEulerUnitAnalytic.exists_unit_model q M R hq
      ((add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM) hR f h1 hTop hs hM
  let e := BoundedEulerEvolution.evolution p hp h1 hTop hs hX hP
  have he : Regular e := ⟨hF.forward_continuous, hF.inverse_continuous,
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hs hX).2.1, fun _ _ _ => rfl, hP⟩
  have agree (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := regular_unit A h1 hTop hc he ht
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (global A t).velocity = BoundedEulerFlow.field f R X t := (agree t ht).velocity
  have hω (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (global A t).vorticity = BoundedEulerTransport.vorticity f R X t := (agree t ht).vorticity
  have hpr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (global A t).pressure =ᵐ[volume] P t := (agree t ht).pressure
  have htv : normPath 6 (fun t => (global A t).velocity) =ᵐ[timeMeasure]
      normPath 6 (BoundedEulerFlow.field f R X) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 0) (b := 1))] with t ht
    simp only [normPath, hv t ht]
  have htp : normPath 3 (fun t => (global A t).pressure) =ᵐ[timeMeasure] normPath 3 P := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 0) (b := 1))] with t ht
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hpr t ht))
  refine ⟨J, hJ, h6.ae_eq htv.symm, hqJ, h3.ae_eq htp.symm, ?_, ?_⟩
  · rw [eLpNorm_congr_ae htv, eLpNorm_congr_ae htp]
    exact hbound
  · intro t ht
    obtain ⟨hU, _, hu, hgrad, hj, hp3, _⟩ := htime t ht
    rw [hv t ht, hω t ht]
    refine ⟨fun x => (hU x).trans (by dsimp [speed]; linarith), support_unit h1 hTop hs hX hq hM ht,
      hu, hgrad, hj, hp3.ae_eq (hpr t ht).symm, ?_⟩
    exact ⟨(BoundedEulerTimeAverages.memLp_four_field_and_bound h1 hTop hs hX hq hM t ht).1,
      (hpr t ht).trans (hRiesz t ht)⟩

theorem pointwise_canonical (A : Family p hp f) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) (hs : IsSolution p hp f (global A)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ x : Plane, Integrable (fun y => (global A t).vorticity y • kernel (x-y)) volume ∧
      (global A t).velocity x = canonicalVelocity (global A t).vorticity x := by
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hj : t ∈ Icc (0 : ℝ) T := ⟨ht, by dsimp [T]; linarith⟩
  have hcT := physicalLaws hs hT
  have hi := hcT.regularFlow.inverse_at t hj
  have hw : (global A t).vorticity =ᵐ[volume] f ∘ (global A t).inverse :=
    (hi.transport_iff _ _).mp (hcT.transport t hj)
  have hw1 := (h1.comp_measurePreserving hi.inverse_measurePreserving).ae_eq hw.symm
  have hwTop := (hTop.comp_measurePreserving hi.inverse_measurePreserving).ae_eq hw.symm
  have hrep := (window A h1 hTop hc hT hj).velocity
  have hnormalized : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hT.le, (div_le_one hT).mpr hj.2⟩
  have hv : Continuous (global A t).velocity := hrep ▸
    ((continuous_slices (A.regular T) hnormalized).2.2.const_smul T⁻¹)
  have he : (global A t).velocity = canonicalVelocity (global A t).vorticity :=
    Measure.eq_of_ae_eq ((hcT.canonical t hj).mono (fun _ hx => hx.2)) hv
      (continuous_canonicalVelocity_of_memLp_one_top hw1 hwTop)
  exact fun x => ⟨integrable_vorticity_smul_kernel_of_memLp_one_top hw1 hwTop x, congrFun he x⟩

/-- Lemma 6.2. The single global history precedes every choice of analytic
exponent, support radius and norm bound. Time infinity denotes the full
forward Cauchy problem. The velocity, flow and pressure in all bounds
are the same fields as in the physical unforced equations. -/
theorem exists_global {f : Plane → ℝ} (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) :
    ∃ g : ℝ → Slice, IsSolution 3 (by norm_num) f g ∧ HomeomorphicTransport f g ∧
      (∀ T : ℝ, 0 < T → PhysicalLaws T f g) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : Plane,
        Integrable (fun y => (g t).vorticity y • kernel (x-y)) volume ∧
          (g t).velocity x = canonicalVelocity (g t).vorticity x) ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (g t).vorticity ⊤ volume ∧
        eLpNorm (g t).vorticity ⊤ volume = eLpNorm f ⊤ volume) ∧
      (∀ G : ℝ → Slice, IsSolution 3 (by norm_num) f G → SameFields g G) ∧
      ∀ q M R : ℝ, 2 < q → 0 ≤ R →
        tsupport f ⊆ Metric.ball (0 : Plane) R →
        (eLpNorm f 1 volume).toReal + (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M →
        ∃ J, AnalyticBounds q M R g J := by
  obtain ⟨A⟩ := exists_family 3 (by norm_num) h1 hTop hc
  have hsol : IsSolution 3 (by norm_num) f (global A) := fun T hT =>
    ⟨normalizedEvolution A h1 hTop hc hT, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨global A, hsol, fun _ ht => physical_transport A h1 hTop hc ht,
    fun _ ht => physicalLaws hsol ht, fun _ ht => pointwise_canonical A h1 hTop hc hsol ht,
    fun _ ht => conserved_essSup hsol hTop ht, fun _ hG => uniqueness hsol hG h1 hTop hc, ?_⟩
  intro q M R hq hR hs hM
  apply analytic A h1 hTop hc hq hR _ hM
  intro x hx
  by_contra hf
  exact hx (Metric.ball_subset_closedBall (hs (subset_tsupport f hf)))

end EulerLean.Euler.Lemma62
