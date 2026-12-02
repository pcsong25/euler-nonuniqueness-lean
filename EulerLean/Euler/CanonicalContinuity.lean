import EulerLean.Euler.CanonicalStability

/-!
# Strong local velocity continuity from strong vorticity paths

Source: Definition1.1 and the strong canonical passage in Section6.1,
PDF pp.3,64–67. This concerns actual common representatives and their Lp
classes. It assumes existing strong vorticity paths, and proves velocity
continuity; it constructs neither the Euler solution nor its compactness.
-/

namespace EulerLean.Euler

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Strong continuity of actual Lp classes gives convergence of the finite
real norm of the representative difference at every physical time. -/
theorem StrongLpPath.tendsto_eLpNorm_sub_toReal
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    {p : ℝ≥0∞} {hp : 1 ≤ p} {μ : Measure Plane}
    (hf : StrongLpPath f p hp μ) (t : Icc (0 : ℝ) 1) :
    Tendsto (fun s : Icc (0 : ℝ) 1 => (eLpNorm (fun x => f s x - f t x) p μ).toReal)
      (𝓝 t) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hc : Tendsto (fun s : Icc (0 : ℝ) 1 => (hf.memLp s s.2).toLp (f s))
      (𝓝 t) (𝓝 ((hf.memLp t t.2).toLp (f t))) := hf.continuous.continuousAt
  have h := (hc.sub_const ((hf.memLp t t.2).toLp (f t))).norm
  simp only [sub_self, norm_zero] at h
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using h

/-- The finite-measure bound, with finiteness proved before taking toReal. -/
theorem eLpNorm_two_toReal_le_of_ae_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    (eLpNorm f 2 μ).toReal ≤ (μ univ).toReal ^ (1 / 2 : ℝ) * C := by
  have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hf
  have hfinite : μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
      ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono hfinite h
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hC, one_div] using hh

/-- Canonical velocity is locally L² for every L¹∩Lq datum with realq>2. -/
theorem memLp_two_canonicalVelocity_restrict_ball {q : ℝ} (hq : 2 < q)
    {ω : Plane → ℝ} (hω1 : MemLp ω 1 volume)
    (hωq : MemLp ω (ENNReal.ofReal q) volume) (R : ℝ) :
    MemLp (canonicalVelocity ω) 2 ((volume : Measure Plane).restrict (Metric.ball 0 R)) := by
  have : IsFiniteMeasure ((volume : Measure Plane).restrict (Metric.ball 0 R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ((memLp_top_canonicalVelocity hq hω1 hωq).restrict _).mono_exponent le_top

/-- The canonical velocity of strong L¹ and Lq vorticity paths is strongly
continuous in local L² through both endpoints of the physical interval. -/
theorem strongLocalL2Path_canonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : ℝ → Plane → ℝ}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hqq : StrongLpPath ω (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (by linarith : 1 < q)) volume) :
    StrongLocalL2Path (fun t => canonicalVelocity (ω t)) := by
  intro R hR
  let μ : Measure Plane := (volume : Measure Plane).restrict (Metric.ball 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm (t : Icc (0 : ℝ) 1) : MemLp (canonicalVelocity (ω t)) 2 μ :=
    memLp_two_canonicalVelocity_restrict_ball hq (h1.memLp t t.2) (hqq.memLp t t.2) R
  refine ⟨fun t ht => hm ⟨t, ht⟩, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s : Icc (0 : ℝ) 1 => (hm s).toLp (canonicalVelocity (ω s)))
    (𝓝 t) (𝓝 ((hm t).toLp (canonicalVelocity (ω t))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (s : Icc (0 : ℝ) 1) :
      ‖(hm s).toLp (canonicalVelocity (ω s)) - (hm t).toLp (canonicalVelocity (ω t))‖ ≤
        (μ univ).toReal ^ (1 / 2 : ℝ) * (canonicalVelocityBoundConstant q *
          ((eLpNorm (fun x => ω s x - ω t x) 1 volume).toReal +
            (eLpNorm (fun x => ω s x - ω t x) (ENNReal.ofReal q) volume).toReal)) := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    apply eLpNorm_two_toReal_le_of_ae_bound
      (mul_nonneg (canonicalVelocityBoundConstant_pos q).le
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    exact Filter.Eventually.of_forall (fun x => norm_canonicalVelocity_sub_le hq
      (h1.memLp s s.2) (hqq.memLp s s.2) (h1.memLp t t.2) (hqq.memLp t t.2) x)
  have hsmall := (((h1.tendsto_eLpNorm_sub_toReal t).add
    (hqq.tendsto_eLpNorm_sub_toReal t)).const_mul (canonicalVelocityBoundConstant q)).const_mul
      ((μ univ).toReal ^ (1 / 2 : ℝ))
  simp only [add_zero, mul_zero] at hsmall
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hsmall

/-- Every-time a.e. equality transfers the entire strong path, with no common
all-time exceptional-set assumption. -/
theorem StrongLpPath.congr_ae {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → Plane → E} {p : ℝ≥0∞} {hp : 1 ≤ p} {μ : Measure Plane}
    (hf : StrongLpPath f p hp μ)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t =ᵐ[μ] g t) : StrongLpPath g p hp μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (g t) p μ :=
    (memLp_congr_ae (hfg t ht)).mp (hf.memLp t ht)
  refine ⟨hm, ?_⟩
  apply hf.continuous.congr
  intro t
  exact MemLp.toLp_congr (hf.memLp t t.2) (hm t t.2) (hfg t t.2)

/-- The same strong localL² continuity belongs to every actual canonical
velocity representative, not just the integral representative. -/
theorem strongLocalL2Path_of_isCanonicalVelocity {q : ℝ} (hq : 2 < q)
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hqq : StrongLpPath ω (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (by linarith : 1 < q)) volume)
    (hcanonical : IsCanonicalVelocity ω u) : StrongLocalL2Path u := by
  intro R hR
  apply (strongLocalL2Path_canonicalVelocity hq h1 hqq R hR).congr_ae
  intro t ht
  apply ae_restrict_of_ae
  filter_upwards [hcanonical t ht] with x hx
  exact hx.2.symm

end EulerLean.Euler
