import EulerLean.Euler.QuadraticConvectionConvergence
import EulerLean.Euler.CanonicalWeakPressureCompactness
import EulerLean.Euler.BoundedEulerMomentum

/-!
# Genuine unforced Euler equations for the actual common compactness limit

Source PDF65, the momentum passage after (6.6). The SAME joint velocity
representative and SAME subsequence from simultaneous compactness are
retained. The pressure is the actual representative of the SAME weak
spacetime L2 class. No branch, pressure or subsequence is reselected.

Actual local spacetime L2 membership gives local velocity and squared
velocity integrability. The actual pressure class gives local pressure
integrability. Compact smooth tests yield genuine L2 covectors/scalars.
The primary Holder pairing passes the linear velocity terms, genuine
quadratic L1 continuity passes convection, and actual weak pressure
pairings pass pressure. ALL tested integrabilities precede splitting
integrals. The actual finite constructed Euler equations supply zero;
uniqueness of limits proves the original unforced momentum and divergence
identities for every interior test.

The final wrapper discharges every convergence and finite-Euler equation
input by ONE application of the existing simultaneous compactness theorem,
retaining its strong time paths and all weak vorticity/pressure pairings.
This is the weak Euler limit ingredient of Lemma6.3. Canonical/curl
identification, the initial trace, time-uniform vorticity bounds, strong
vorticity transport and the final manuscript assembly remain separate.
No global velocity L2 or desired limiting PDE identity is assumed.
-/

noncomputable section
namespace EulerLean.Euler.TestedEulerLimit
open Set Filter MeasureTheory WeakEquation QuadraticConvectionConvergence BoundedEulerTimeAverages
open scoped ENNReal Topology

abbrev SpaceTime := ℝ × Plane

/-- Actual local product measure in ambient spacetime coordinates. -/
theorem localMeasure_eq_volume_restrict (r : ℝ) :
    LocalSpacetimeVelocityConvergence.localMeasure r =
      (volume : Measure SpaceTime).restrict (Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) r) := by
  rw [localMeasure_eq_restrict, spacetimeVolume,
    Measure.restrict_restrict (by measurability : MeasurableSet (univ ×ˢ Metric.ball (0 : Plane) r))]
  simp only [spacetimeSlab, prod_inter_prod, inter_univ, univ_inter]

instance finite_localMeasure (r : ℝ) :
    IsFiniteMeasure (LocalSpacetimeVelocityConvergence.localMeasure r) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have : IsFiniteMeasure ((volume : Measure Plane).restrict (Metric.ball (0 : Plane) r)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  dsimp only [LocalSpacetimeVelocityConvergence.localMeasure, BoundedEulerTimeAverages.timeMeasure]
  infer_instance

theorem local_integrability {u : ℝ → Plane → Plane}
    (hu : StrongLocalL2Path u) (hum : StronglyMeasurable (Function.uncurry u))
    (Q : Lp ℝ 2 spacetimeVolume) : LocalEulerIntegrability u (Function.curry Q) := by
  have hlocal (r : ℝ) (hr : 0 < r) :
      MemLp (Function.uncurry u) 2 (LocalSpacetimeVelocityConvergence.localMeasure r) :=
    LocalSpacetimeVelocityConvergence.memLp_prod_of_strong_path (hu r hr) hum.aestronglyMeasurable
  have hvelocity : LocallyIntegrableOn (Function.uncurry u) spacetimeSlab := by
    intro p hp
    let r := ‖p.2‖ + 1
    have hr : 0 < r := by dsimp only [r]; positivity
    refine ⟨Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) r,
      nhdsWithin_le_nhds ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hp.1, ?_⟩), ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right, r] using lt_add_one ‖p.2‖
    · have hi := (hlocal r hr).integrable (by norm_num)
      rwa [localMeasure_eq_volume_restrict] at hi
  have hsquare : LocallyIntegrableOn (fun p : SpaceTime => ‖u p.1 p.2‖ ^ 2) spacetimeSlab := by
    intro p hp
    let r := ‖p.2‖ + 1
    have hr : 0 < r := by dsimp only [r]; positivity
    refine ⟨Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) r,
      nhdsWithin_le_nhds ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hp.1, ?_⟩), ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right, r] using lt_add_one ‖p.2‖
    · have hi := (memLp_two_iff_integrable_sq_norm (hlocal r hr).aestronglyMeasurable).mp (hlocal r hr)
      rwa [localMeasure_eq_volume_restrict] at hi
  have : IsLocallyFiniteMeasure spacetimeVolume := by
    unfold spacetimeVolume
    infer_instance
  exact ⟨hvelocity, hsquare, locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp Q).locallyIntegrable (by norm_num))⟩

/-- Genuine L2-L2 evaluation pairing, with actual integrability and representatives. -/
theorem linear_pairing {μ : Measure SpaceTime} {L : SpaceTime → Plane →L[ℝ] ℝ}
    (hL : MemLp L 2 μ) {f : SpaceTime → Plane} (hf : MemLp f 2 μ) :
    Integrable (fun p => L p (f p)) μ ∧
      (∫ p, L p (f p) ∂μ) =
        (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).lpPairing μ 2 2 (hL.toLp L) (hf.toLp f) := by
  let B := ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)
  have heq : (fun p => B ((hL.toLp L) p) ((hf.toLp f) p)) =ᵐ[μ] fun p => L p (f p) := by
    filter_upwards [hL.coeFn_toLp, hf.coeFn_toLp] with p hL hf
    rw [hL, hf]
    rfl
  refine ⟨(memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp _) (Lp.memLp _))).congr heq, ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact (integral_congr_ae heq).symm

theorem compact_linear_convergence {f : ℕ → ℝ → Plane → Plane} {g : ℝ → Plane → Plane}
    (hlocal : ∀ r : ℝ, 0 < r →
      (∀ n, MemLp (Function.uncurry (f n)) 2 (LocalSpacetimeVelocityConvergence.localMeasure r)) ∧
        MemLp (Function.uncurry g) 2 (LocalSpacetimeVelocityConvergence.localMeasure r) ∧
        Tendsto (fun n => (eLpNorm (fun p : SpaceTime => f n p.1 p.2 - g p.1 p.2)
          2 (LocalSpacetimeVelocityConvergence.localMeasure r)).toReal) atTop (𝓝 0))
    {L : SpaceTime → Plane →L[ℝ] ℝ} (hL : Continuous L) (hcL : HasCompactSupport L) :
    (∀ n, Integrable (fun p => L p (f n p.1 p.2)) spacetimeVolume) ∧
      Integrable (fun p => L p (g p.1 p.2)) spacetimeVolume ∧
      Tendsto (fun n => ∫ p, L p (f n p.1 p.2) ∂spacetimeVolume) atTop
        (𝓝 (∫ p, L p (g p.1 p.2) ∂spacetimeVolume)) := by
  obtain ⟨R, hR, hb⟩ := hcL.isBounded.exists_pos_norm_le
  let r := R + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hz (p : SpaceTime) (hp : p ∉ univ ×ˢ Metric.ball (0 : Plane) r) : L p = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hp
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact ((norm_snd_le p).trans (hb p hs)).trans_lt (by dsimp only [r]; linarith)
  have hLp : MemLp L 2 (LocalSpacetimeVelocityConvergence.localMeasure r) :=
    hL.memLp_of_hasCompactSupport hcL
  have hloc := hlocal r hr
  have hconv := toLp_tendsto_of_norm_sub hloc.1 hloc.2.1 hloc.2.2
  let P := (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).lpPairing
    (LocalSpacetimeVelocityConvergence.localMeasure r) 2 2 (hLp.toLp L)
  have hp := (P.continuous.tendsto _).comp hconv
  have hfull (v : ℝ → Plane → Plane)
      (hv : MemLp (Function.uncurry v) 2 (LocalSpacetimeVelocityConvergence.localMeasure r)) :
      Integrable (fun p => L p (v p.1 p.2)) spacetimeVolume ∧
        (∫ p, L p (v p.1 p.2) ∂spacetimeVolume) = P (hv.toLp (Function.uncurry v)) := by
    have hi := linear_pairing hLp hv
    have hzero (p : SpaceTime) (h : p ∉ univ ×ˢ Metric.ball (0 : Plane) r) : L p (v p.1 p.2) = 0 := by
      rw [hz p h, zero_apply]
    have hi' := hi.1
    rw [localMeasure_eq_restrict] at hi'
    refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hi' hzero, ?_⟩
    rw [← hi.2, localMeasure_eq_restrict]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  refine ⟨fun n => (hfull (f n) (hloc.1 n)).1, (hfull g hloc.2.1).1, ?_⟩
  rw [(hfull g hloc.2.1).2]
  exact hp.congr' (Eventually.of_forall fun n => (hfull (f n) (hloc.1 n)).2.symm)

theorem regular_derivative_test {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : SpaceTime → F}
    (hφ : IsInteriorTest φ) (L : (SpaceTime →L[ℝ] F) →L[ℝ] E) :
    Continuous (fun p => L (fderiv ℝ φ p)) ∧ HasCompactSupport (fun p => L (fderiv ℝ φ p)) :=
  ⟨L.continuous.comp (hφ.smooth.continuous_fderiv (by simp)),
    (hφ.compactSupport.fderiv ℝ).comp_left (map_zero L)⟩

def timeOperator : (SpaceTime →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (innerSLFlip ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Plane ((1, 0) : SpaceTime))

@[simp] theorem timeOperator_apply (D : SpaceTime →L[ℝ] Plane) (v : Plane) :
    timeOperator D v = inner ℝ v (D (1, 0)) := rfl

def divergenceOperator : (SpaceTime →L[ℝ] Plane) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0, 1) : SpaceTime)) +
    Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0, Complex.I) : SpaceTime))

@[simp] theorem divergenceOperator_apply (φ : SpaceTime → Plane) (p : SpaceTime) :
    divergenceOperator (fderiv ℝ φ p) = spatialTestDivergence φ p := rfl

def scalarSpatialOperator : (SpaceTime →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane SpaceTime ℝ).flip
    ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))

@[simp] theorem scalarSpatialOperator_apply (D : SpaceTime →L[ℝ] ℝ) (v : Plane) :
    scalarSpatialOperator D v = D (0, v) := rfl

/-- The pressure test is genuine L2 before evaluating a weak pressure limit. -/
theorem memLp_divergence_test {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) :
    MemLp (spatialTestDivergence φ) 2 spacetimeVolume := by
  have : IsFiniteMeasureOnCompacts spacetimeVolume := by
    unfold spacetimeVolume
    infer_instance
  have hreg := regular_derivative_test hφ divergenceOperator
  exact hreg.1.memLp_of_hasCompactSupport hreg.2

theorem scalar_pairing {μ : Measure SpaceTime} {f k : SpaceTime → ℝ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    Integrable (fun p => f p * k p) μ ∧
      (∫ p, f p * k p ∂μ) = inner ℝ (hf.toLp f) (hk.toLp k) := by
  have heq : (fun p => inner ℝ ((hf.toLp f) p) ((hk.toLp k) p)) =ᵐ[μ] fun p => f p * k p := by
    filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with p hf hk
    rw [hf, hk, real_inner_comm]
    rfl
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq,
    (integral_congr_ae heq).symm.trans (L2.inner_def _ _).symm⟩

theorem weak_pressure_convergence {P : ℕ → ℝ → Plane → ℝ}
    (hP : ∀ n, MemLp (Function.uncurry (P n)) 2 spacetimeVolume)
    {Q : Lp ℝ 2 spacetimeVolume}
    (hweak : ∀ k : Lp ℝ 2 spacetimeVolume, Tendsto
      (fun n => inner ℝ ((hP n).toLp (Function.uncurry (P n))) k) atTop (𝓝 (inner ℝ Q k)))
    {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) :
    (∀ n, Integrable (fun p => P n p.1 p.2 * spatialTestDivergence φ p) spacetimeVolume) ∧
      Integrable (fun p => Q p * spatialTestDivergence φ p) spacetimeVolume ∧
      Tendsto (fun n => ∫ p, P n p.1 p.2 * spatialTestDivergence φ p ∂spacetimeVolume)
        atTop (𝓝 (∫ p, Q p * spatialTestDivergence φ p ∂spacetimeVolume)) := by
  have hD := memLp_divergence_test hφ
  have heq : (Lp.memLp Q).toLp (Q : SpaceTime → ℝ) = Q := Lp.toLp_coeFn Q (Lp.memLp Q)
  refine ⟨fun n => (scalar_pairing (hP n) hD).1, (scalar_pairing (Lp.memLp Q) hD).1, ?_⟩
  rw [(scalar_pairing (Lp.memLp Q) hD).2, heq]
  exact (hweak (hD.toLp (spatialTestDivergence φ))).congr'
    (Eventually.of_forall fun n => (scalar_pairing (hP n) hD).2.symm)

/-- SAME representatives and subsequence: the actual finite Euler momentum
and divergence equations pass to the genuine local strong velocity limit
and the actual weak spacetime pressure class. No limiting PDE is an input. -/
theorem weakEuler_of_common_limits {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {P : ℕ → ℝ → Plane → ℝ}
    (hP : ∀ n, JointPoissonPressure (BoundedEulerFlow.field (w₀ n) R (X n)) (P n))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (r : ℝ) (hr : 0 < r), TendstoUniformly
      (fun n t => CanonicalLocalTimeCompactness.fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : CanonicalLocalTimeCompactness.Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {Q : Lp ℝ 2 spacetimeVolume}
    (hweak : ∀ k : Lp ℝ 2 spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimePressureL2.pressureClass (hP n)) k) atTop (𝓝 (inner ℝ Q k))) :
    IsWeakEuler u (Function.curry Q) := by
  have hlocal (r : ℝ) (hr : 0 < r) :=
    LocalSpacetimeVelocityConvergence.constructed_spacetime_convergence
      h1 hTop hs hX hu hum hr (hconv r hr)
  have hLI := local_integrability hu hum Q
  have he (n : ℕ) := BoundedEulerMomentum.weakEuler (h1 n) (hTop n) (hs n) (hX n) (hP n)
  refine ⟨⟨hLI, fun φ hφ => momentumDensity_integrable hLI hφ, ?_⟩,
    ⟨hLI.velocity, fun ψ hψ => divergenceDensity_integrable hLI.velocity hψ, ?_⟩⟩
  · intro φ hφ
    have ht := compact_linear_convergence hlocal (regular_derivative_test hφ timeOperator).1
      (regular_derivative_test hφ timeOperator).2
    have ht' :
        (∀ n, Integrable (fun p : SpaceTime => inner ℝ (BoundedEulerFlow.field (w₀ n) R (X n) p.1 p.2)
          (timeTestDerivative φ p)) spacetimeVolume) ∧
        Integrable (fun p : SpaceTime => inner ℝ (u p.1 p.2) (timeTestDerivative φ p)) spacetimeVolume ∧
        Tendsto (fun n => ∫ p, inner ℝ (BoundedEulerFlow.field (w₀ n) R (X n) p.1 p.2)
          (timeTestDerivative φ p) ∂spacetimeVolume) atTop
          (𝓝 (∫ p, inner ℝ (u p.1 p.2) (timeTestDerivative φ p) ∂spacetimeVolume)) := by
      simpa only [timeOperator_apply, timeTestDerivative] using ht
    have hq := test_convergence hlocal hφ
    have hp := weak_pressure_convergence (fun n => (hP n).2.1) hweak hφ
    have hsplit (v : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ)
        (htI : Integrable (fun z : SpaceTime => inner ℝ (v z.1 z.2) (timeTestDerivative φ z)) spacetimeVolume)
        (hqI : Integrable (convection v φ) spacetimeVolume)
        (hpI : Integrable (fun z : SpaceTime => p z.1 z.2 * spatialTestDivergence φ z) spacetimeVolume) :
        (∫ z, momentumDensity v p φ z ∂spacetimeVolume) =
          ((∫ z, inner ℝ (v z.1 z.2) (timeTestDerivative φ z) ∂spacetimeVolume) +
            ∫ z, convection v φ z ∂spacetimeVolume) +
            ∫ z, p z.1 z.2 * spatialTestDivergence φ z ∂spacetimeVolume := by
      change (∫ z, (inner ℝ (v z.1 z.2) (timeTestDerivative φ z) + convection v φ z) +
        p z.1 z.2 * spatialTestDivergence φ z ∂spacetimeVolume) = _
      calc
        _ = (∫ z, inner ℝ (v z.1 z.2) (timeTestDerivative φ z) + convection v φ z ∂spacetimeVolume) +
            ∫ z, p z.1 z.2 * spatialTestDivergence φ z ∂spacetimeVolume := by
          simpa only [Pi.add_apply] using integral_add (htI.add hqI) hpI
        _ = _ := congrArg (fun a => a + ∫ z, p z.1 z.2 * spatialTestDivergence φ z ∂spacetimeVolume)
          (by simpa only [Pi.add_apply] using integral_add htI hqI)
    have hmoment : Tendsto
        (fun n => ∫ p, momentumDensity (BoundedEulerFlow.field (w₀ n) R (X n)) (P n) φ p ∂spacetimeVolume)
        atTop (𝓝 (∫ p, momentumDensity u (Function.curry Q) φ p ∂spacetimeVolume)) := by
      rw [hsplit u (Function.curry Q) ht'.2.1 hq.2.1 hp.2.1]
      exact ((ht'.2.2.add hq.2.2).add hp.2.2).congr'
        (Eventually.of_forall fun n =>
          (hsplit _ (P n) (ht'.1 n) (hq.1 n) (hp.1 n)).symm)
    have hz : Tendsto
        (fun n => ∫ p, momentumDensity (BoundedEulerFlow.field (w₀ n) R (X n)) (P n) φ p ∂spacetimeVolume)
        atTop (𝓝 0) := by
      have heq : (fun n => ∫ p, momentumDensity (BoundedEulerFlow.field (w₀ n) R (X n)) (P n) φ p
          ∂spacetimeVolume) = fun _ : ℕ => 0 := funext fun n => (he n).1.momentum_eq φ hφ
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hmoment hz
  · intro ψ hψ
    have hd := compact_linear_convergence hlocal (regular_derivative_test hψ scalarSpatialOperator).1
      (regular_derivative_test hψ scalarSpatialOperator).2
    have hd' : Tendsto (fun n => ∫ p, divergenceDensity
        (BoundedEulerFlow.field (w₀ n) R (X n)) ψ p ∂spacetimeVolume) atTop
        (𝓝 (∫ p, divergenceDensity u ψ p ∂spacetimeVolume)) := hd.2.2
    have hz : Tendsto (fun n => ∫ p, divergenceDensity
        (BoundedEulerFlow.field (w₀ n) R (X n)) ψ p ∂spacetimeVolume) atTop (𝓝 0) := by
      have heq : (fun n => ∫ p, divergenceDensity (BoundedEulerFlow.field (w₀ n) R (X n)) ψ p
          ∂spacetimeVolume) = fun _ : ℕ => 0 := funext fun n => (he n).2.divergence_eq ψ hψ
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hd' hz

/-- One construction, without branch or subsequence reselection: the
actual finite Euler data give the common strong velocity/weak vorticity/
weak pressure limits and the genuine unforced Euler equation of the SAME
joint velocity representative and SAME pressure-class representative. -/
theorem exists_common_weakEuler {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a ∉ Metric.closedBall (0 : Plane) R → w₀ b n a = 0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal +
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ P : B → ℕ → ℝ → Plane → ℝ,
      ∃ hP : ∀ b n, JointPoissonPressure (BoundedEulerFlow.field (w₀ b n) R (X b n)) (P b n),
        (∀ b n t, t ∈ Icc (0 : ℝ) 1 → MemLp (P b n t) 3 volume ∧
          (eLpNorm (P b n t) 3 volume).toReal ≤ BoundedEulerPressureBounds.uniformBound q M R) ∧
        ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
          ∃ hS : ∀ b, StrongLocalL2Path (u b),
            ∃ w Q : B → Lp ℝ 2 spacetimeVolume, ∃ σ : ℕ → ℕ, StrictMono σ ∧
              (∀ b, ‖w b‖ ≤ SpacetimeVorticityL2.bound q M R ∧
                ‖Q b‖ ≤ SpacetimePressureL2.bound q M R) ∧
              (∀ b (r : ℝ) (hr : 0 < r), TendstoUniformly
                (fun n t => CanonicalLocalTimeCompactness.fieldClass
                  (h1 b (σ n)) (hTop b (σ n)) (hs b (σ n)) (hX b (σ n)) r hr t)
                (fun t : CanonicalLocalTimeCompactness.Time => ((hS b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
              (∀ b (f : Lp ℝ 2 spacetimeVolume), Tendsto
                (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 b (σ n)) (hTop b (σ n))
                  (hs b (σ n)) (hX b (σ n))) f) atTop (𝓝 (inner ℝ (w b) f))) ∧
              (∀ b (f : Lp ℝ 2 spacetimeVolume), Tendsto
                (fun n => inner ℝ (SpacetimePressureL2.pressureClass (hP b (σ n))) f)
                atTop (𝓝 (inner ℝ (Q b) f))) ∧
              ∀ b, IsWeakEuler (u b) (Function.curry (Q b)) := by
  obtain ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ⟩ :=
    CanonicalWeakPressureCompactness.exists_common_subsequence hq w₀ h1 hTop hs X hX hM
  refine ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ, ?_⟩
  intro b
  exact weakEuler_of_common_limits (fun n => h1 b (σ n)) (fun n => hTop b (σ n))
    (fun n => hs b (σ n)) (fun n => hX b (σ n)) (fun n => hP b (σ n))
    (hS b) (hum b) (hconv b) (hQ b)

end EulerLean.Euler.TestedEulerLimit
