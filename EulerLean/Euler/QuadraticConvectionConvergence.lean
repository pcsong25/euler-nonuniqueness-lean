import EulerLean.Euler.LocalSpacetimeVelocityConvergence
import EulerLean.Euler.WeakIntegrability
import Mathlib.MeasureTheory.Function.Holder

/-!
# Actual quadratic convection passage from strong local spacetime L2

Source PDF65, the nonlinear passage following (6.6): actual quadratic
products converge in local spacetime L1. Primary Holder continuous
bilinear maps construct the genuine product classes. An essentially
bounded operator field multiplies L2 continuously; the actual tested
quadratic density is a genuine L1 class and its strong L1 convergence
precedes any integral passage. Every integral used here is proved
integrable before its identification with the L2 pairing.

For a smooth compact interior vector test the bounded operator field is
its ACTUAL spatial Frechet derivative. Compact support selects one finite
observation ball, and the actual derivative vanishes outside that ball.
Thus local spacetime convergence proves the whole-plane convection
pairing without global L2 velocity. The application to an already selected
Euler family retains its representative and subsequence. The final
existence wrapper discharges every analytic convergence input from the
actual constructed family, with ONE index before all branches and tests.

This proves the quadratic tested term only. The linear time term, weak
pressure passage, canonical identification and the full Euler-limit
assembly remain separate. No weak momentum equation is assumed or claimed.
-/

noncomputable section
namespace EulerLean.Euler.QuadraticConvectionConvergence
open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Actual multiplication by an essentially bounded field of real planar operators. -/
def multiply (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ) :
    Lp Plane 2 μ →L[ℝ] Lp Plane 2 μ :=
  (ContinuousLinearMap.id ℝ (Plane →L[ℝ] Plane)).holderL μ ⊤ 2 2 (hA.toLp A)

theorem multiply_ae (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    {f : α → Plane} (hf : MemLp f 2 μ) :
    multiply A hA (hf.toLp f) =ᵐ[μ] fun x => A x (f x) := by
  have hh := (ContinuousLinearMap.id ℝ (Plane →L[ℝ] Plane)).coeFn_holder
    (r := 2) (hA.toLp A) (hf.toLp f)
  filter_upwards [hh, hA.coeFn_toLp, hf.coeFn_toLp] with x hx ha hf
  simpa only [multiply, ContinuousLinearMap.holderL_apply_apply, ha, hf,
    ContinuousLinearMap.id_apply] using hx

theorem tested_integrable_and_pairing (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    {f : α → Plane} (hf : MemLp f 2 μ) :
    Integrable (fun x => inner ℝ (f x) (A x (f x))) μ ∧
      (∫ x, inner ℝ (f x) (A x (f x)) ∂μ) =
        inner ℝ (hf.toLp f) (multiply A hA (hf.toLp f)) := by
  have heq : (fun x => inner ℝ ((hf.toLp f) x) ((multiply A hA (hf.toLp f)) x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (A x (f x))) := by
    filter_upwards [hf.coeFn_toLp, multiply_ae A hA hf] with x hx hy
    rw [hx, hy]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq,
    (integral_congr_ae heq).symm.trans (L2.inner_def _ _).symm⟩

/-- Strong L2 convergence gives convergence of actual quadratic tested integrals. -/
theorem integral_convergence (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    {f : ℕ → α → Plane} {g : α → Plane} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    (∀ n, Integrable (fun x => inner ℝ (f n x) (A x (f n x))) μ) ∧
      Integrable (fun x => inner ℝ (g x) (A x (g x))) μ ∧
      Tendsto (fun n => ∫ x, inner ℝ (f n x) (A x (f n x)) ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (g x) (A x (g x)) ∂μ)) := by
  refine ⟨fun n => (tested_integrable_and_pairing A hA (hf n)).1,
    (tested_integrable_and_pairing A hA hg).1, ?_⟩
  simp_rw [(tested_integrable_and_pairing A hA (hf _)).2,
    (tested_integrable_and_pairing A hA hg).2]
  exact hconv.inner (((multiply A hA).continuous.tendsto _).comp hconv)

/-- The genuine L1 class of the actual tested quadratic density. -/
def quadraticClass (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    (f : Lp Plane 2 μ) : Lp ℝ 1 μ :=
  (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).holderL μ 2 2 1 f (multiply A hA f)

theorem quadraticClass_ae (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    {f : α → Plane} (hf : MemLp f 2 μ) :
    quadraticClass A hA (hf.toLp f) =ᵐ[μ] fun x => inner ℝ (f x) (A x (f x)) := by
  have heq := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).coeFn_holder (r := 1)
    (hf.toLp f) (multiply A hA (hf.toLp f))
  filter_upwards [heq, hf.coeFn_toLp, multiply_ae A hA hf] with x hx hf hA
  change _ = inner ℝ (((MemLp.toLp f _) : Lp Plane 2 μ) x)
    ((multiply A _ ((MemLp.toLp f _) : Lp Plane 2 μ)) x) at hx
  rw [hf, hA] at hx
  exact hx

/-- The tested quadratic densities themselves converge in genuine L1,
before any integral pairing is taken. -/
theorem strong_one_convergence (A : α → Plane →L[ℝ] Plane) (hA : MemLp A ⊤ μ)
    {f : ℕ → α → Plane} {g : α → Plane} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => (eLpNorm (fun x => inner ℝ (f n x) (A x (f n x)) -
      inner ℝ (g x) (A x (g x))) 1 μ).toReal) atTop (𝓝 0) := by
  have hcont : Continuous (quadraticClass A hA) :=
    ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).holderL μ 2 2 1).continuous.clm_apply
      (multiply A hA).continuous
  have hquad := (hcont.tendsto (hg.toLp g)).comp hconv
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hquad
  apply hnorm.congr'
  filter_upwards [] with n
  have heq : (quadraticClass A hA ((hf n).toLp (f n)) - quadraticClass A hA (hg.toLp g)) =ᵐ[μ]
      (fun x => inner ℝ (f n x) (A x (f n x)) - inner ℝ (g x) (A x (g x))) := by
    filter_upwards [Lp.coeFn_sub (quadraticClass A hA ((hf n).toLp (f n)))
      (quadraticClass A hA (hg.toLp g)), quadraticClass_ae A hA (hf n),
      quadraticClass_ae A hA hg] with x hx hf hg
    rw [hx, Pi.sub_apply, hf, hg]
  change ‖quadraticClass A hA ((hf n).toLp (f n)) - quadraticClass A hA (hg.toLp g)‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae heq]

/-- The actual spatial restriction of the full spacetime derivative. -/
def spatialPart : ((ℝ × Plane) →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  (ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) Plane).flip
    ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))

@[simp] theorem spatialPart_apply (L : (ℝ × Plane) →L[ℝ] Plane) (v : Plane) :
    spatialPart L v = L (0, v) := rfl

theorem memLp_spatialDerivative {φ : ℝ × Plane → Plane}
    (hφ : WeakEquation.IsInteriorTest φ) (μ : Measure (ℝ × Plane)) :
    MemLp (fun p => spatialPart (fderiv ℝ φ p)) ⊤ μ := by
  exact ((hφ.smooth.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport
    (hφ.compactSupport.fderiv ℝ) μ).continuousLinearMap_comp spatialPart

theorem toLp_tendsto_of_norm_sub {f : ℕ → α → Plane} {g : α → Plane}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => (eLpNorm (fun x => f n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [← MemLp.toLp_sub, Lp.norm_toLp]
  exact hconv.congr' (Eventually.of_forall fun _ => rfl)

/-- The actual convection term, without either the time or pressure term. -/
def convection (u : ℝ → Plane → Plane) (φ : ℝ × Plane → Plane) (p : ℝ × Plane) : ℝ :=
  inner ℝ (u p.1 p.2) (WeakEquation.spatialTestDerivative φ p (u p.1 p.2))

theorem local_test_convergence {f : ℕ → ℝ → Plane → Plane} {g : ℝ → Plane → Plane}
    {r : ℝ} (hf : ∀ n, MemLp (Function.uncurry (f n)) 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hg : MemLp (Function.uncurry g) 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hconv : Tendsto (fun n => (eLpNorm (fun p : ℝ × Plane => f n p.1 p.2 - g p.1 p.2)
      2 (LocalSpacetimeVelocityConvergence.localMeasure r)).toReal) atTop (𝓝 0))
    {φ : ℝ × Plane → Plane} (hφ : WeakEquation.IsInteriorTest φ) :
    (∀ n, Integrable (convection (f n) φ) (LocalSpacetimeVelocityConvergence.localMeasure r)) ∧
      Integrable (convection g φ) (LocalSpacetimeVelocityConvergence.localMeasure r) ∧
      Tendsto (fun n => ∫ p, convection (f n) φ p ∂LocalSpacetimeVelocityConvergence.localMeasure r)
        atTop (𝓝 (∫ p, convection g φ p ∂LocalSpacetimeVelocityConvergence.localMeasure r)) := by
  exact integral_convergence (fun p => spatialPart (fderiv ℝ φ p))
    (memLp_spatialDerivative hφ _) hf hg (toLp_tendsto_of_norm_sub hf hg hconv)

theorem localMeasure_eq_restrict (r : ℝ) :
    LocalSpacetimeVelocityConvergence.localMeasure r =
      WeakEquation.spacetimeVolume.restrict (univ ×ˢ Metric.ball (0 : Plane) r) := by
  rw [LocalSpacetimeVelocityConvergence.localMeasure,
    Flow.spacetimeVolume_eq_restrictedTime_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem exists_test_ball {φ : ℝ × Plane → Plane} (hφ : WeakEquation.IsInteriorTest φ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : ℝ × Plane, p ∉ univ ×ˢ Metric.ball (0 : Plane) r →
      fderiv ℝ φ p = 0 := by
  obtain ⟨R, hR, hbound⟩ := hφ.compactSupport.isBounded.exists_pos_norm_le
  refine ⟨R + 1, by positivity, ?_⟩
  intro p hp
  apply fderiv_of_notMem_tsupport
  intro hs
  apply hp
  refine ⟨mem_univ _, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact ((norm_snd_le p).trans (hbound p hs)).trans_lt (by linarith)

/-- Compact support turns genuine local product-L2 convergence into the
actual whole-plane Euler convection pairing, without global velocity L2. -/
theorem test_convergence {f : ℕ → ℝ → Plane → Plane} {g : ℝ → Plane → Plane}
    (hlocal : ∀ r : ℝ, 0 < r →
      (∀ n, MemLp (Function.uncurry (f n)) 2 (LocalSpacetimeVelocityConvergence.localMeasure r)) ∧
        MemLp (Function.uncurry g) 2 (LocalSpacetimeVelocityConvergence.localMeasure r) ∧
        Tendsto (fun n => (eLpNorm (fun p : ℝ × Plane => f n p.1 p.2 - g p.1 p.2)
          2 (LocalSpacetimeVelocityConvergence.localMeasure r)).toReal) atTop (𝓝 0))
    {φ : ℝ × Plane → Plane} (hφ : WeakEquation.IsInteriorTest φ) :
    (∀ n, Integrable (convection (f n) φ) WeakEquation.spacetimeVolume) ∧
      Integrable (convection g φ) WeakEquation.spacetimeVolume ∧
      Tendsto (fun n => ∫ p, convection (f n) φ p ∂WeakEquation.spacetimeVolume)
        atTop (𝓝 (∫ p, convection g φ p ∂WeakEquation.spacetimeVolume)) := by
  obtain ⟨r, hr, hz⟩ := exists_test_ball hφ
  have hzero (u : ℝ → Plane → Plane) (p : ℝ × Plane)
      (hp : p ∉ univ ×ˢ Metric.ball (0 : Plane) r) : convection u φ p = 0 := by
    simp [convection, WeakEquation.spatialTestDerivative, hz p hp]
  have hlocal' := hlocal r hr
  have hi := local_test_convergence hlocal'.1 hlocal'.2.1 hlocal'.2.2 hφ
  have hfull (u : ℝ → Plane → Plane)
      (hu : Integrable (convection u φ) (LocalSpacetimeVelocityConvergence.localMeasure r)) :
      Integrable (convection u φ) WeakEquation.spacetimeVolume := by
    rw [localMeasure_eq_restrict] at hu
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hu (hzero u)
  have heq (u : ℝ → Plane → Plane) :
      (∫ p, convection u φ p ∂LocalSpacetimeVelocityConvergence.localMeasure r) =
        ∫ p, convection u φ p ∂WeakEquation.spacetimeVolume := by
    rw [localMeasure_eq_restrict]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero u)
  refine ⟨fun n => hfull (f n) (hi.1 n), hfull g hi.2.1, ?_⟩
  simpa only [heq] using hi.2.2

/-- Application to a previously selected actual Euler sequence: the
representative and subsequence are preserved, including when they also
carry weak vorticity and pressure convergence. -/
theorem constructed_test_convergence {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (r : ℝ) (hr : 0 < r), TendstoUniformly
      (fun n t => CanonicalLocalTimeCompactness.fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : CanonicalLocalTimeCompactness.Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {φ : ℝ × Plane → Plane} (hφ : WeakEquation.IsInteriorTest φ) :
    (∀ n, Integrable (convection (BoundedEulerFlow.field (w₀ n) R (X n)) φ)
      WeakEquation.spacetimeVolume) ∧
      Integrable (convection u φ) WeakEquation.spacetimeVolume ∧
      Tendsto (fun n => ∫ p, convection (BoundedEulerFlow.field (w₀ n) R (X n)) φ p
        ∂WeakEquation.spacetimeVolume) atTop
        (𝓝 (∫ p, convection u φ p ∂WeakEquation.spacetimeVolume)) := by
  exact test_convergence (fun r hr =>
    LocalSpacetimeVelocityConvergence.constructed_spacetime_convergence
      h1 hTop hs hX hu hum hr (hconv r hr)) hφ

/-- The actual constructed Euler family supplies the common subsequence,
joint representatives and every local strong convergence input. The SAME
index works for all branches, all positive real balls, and all interior tests. -/
theorem exists_common_convection_limit {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ b n x = 0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal +
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
      ∃ hu : ∀ b, StrongLocalL2Path (u b), ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ b (r : ℝ) (hr : 0 < r), TendstoUniformly
          (fun n t => CanonicalLocalTimeCompactness.fieldClass
            (h1 b (σ n)) (hTop b (σ n)) (hs b (σ n)) (hX b (σ n)) r hr t)
          (fun t : CanonicalLocalTimeCompactness.Time => ((hu b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
        ∀ b (φ : ℝ × Plane → Plane), WeakEquation.IsInteriorTest φ →
          (∀ n, Integrable (convection (BoundedEulerFlow.field (w₀ b (σ n)) R (X b (σ n))) φ)
            WeakEquation.spacetimeVolume) ∧
          Integrable (convection (u b) φ) WeakEquation.spacetimeVolume ∧
          Tendsto (fun n => ∫ p, convection (BoundedEulerFlow.field (w₀ b (σ n)) R (X b (σ n))) φ p
            ∂WeakEquation.spacetimeVolume) atTop
            (𝓝 (∫ p, convection (u b) φ p ∂WeakEquation.spacetimeVolume)) := by
  obtain ⟨u, hum, hu, σ, hσ, hconv, hlocal⟩ :=
    LocalSpacetimeVelocityConvergence.exists_common_spacetime_limit hq w₀ h1 hTop hs X hX hM
  exact ⟨u, hum, hu, σ, hσ, hconv, fun b _ hφ => test_convergence (hlocal b) hφ⟩

end EulerLean.Euler.QuadraticConvectionConvergence
