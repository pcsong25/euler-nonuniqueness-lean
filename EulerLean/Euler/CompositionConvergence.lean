import EulerLean.Euler.CompositionEstimate
import EulerLean.Euler.Compactness
import EulerLean.Euler.FlowSupport
import EulerLean.Euler.StrongLpInterpolation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Uniform-in-time convergence of compact test compositions

Source: Lemma 6.5, PDF p. 66, arXiv:2610.40553v1. These are conditional
consequences of the actual uniform-terminal-time local inverse convergence in
(6.8). They do not prove or assume as a theorem the rough-flow compactness
argument of Lemma 6.4.
-/

namespace EulerLean.Euler

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

/-- A bounded displacement pulls the actual compact test support into one
common ball. The exceptional set may depend on the individual map and time. -/
theorem composition_ae_zero_outside_ball_of_displacement
    {g : Plane → ℝ} {F : Plane → Plane} {R U : ℝ}
    (hsupport : tsupport g ⊆ Metric.ball 0 R)
    (hdisplacement : ∀ᵐ x ∂(volume : Measure Plane), ‖F x - x‖ ≤ U) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 (R + U) → g (F x) = 0 := by
  filter_upwards [hdisplacement] with x hx
  intro hout
  by_contra hnonzero
  have hin : F x ∈ Metric.ball 0 R := hsupport (subset_tsupport g hnonzero)
  have hnorm : ‖F x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hin
  have htriangle : ‖x‖ ≤ ‖F x - x‖ + ‖F x‖ := by
    simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (x - F x) (F x)
  apply hout
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

/-- Compact continuous tests composed with actual measure-preserving maps have
finite genuine seminorms, at every exponent. -/
theorem memLp_compact_composition_difference {F G : Plane → Plane}
    (hF : MeasurePreserving F volume volume) (hG : MeasurePreserving G volume volume)
    {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (p : ℝ≥0∞) :
    MemLp (fun x ↦ g (F x) - g (G x)) p volume := by
  have hmem : MemLp g p volume := hg.memLp_of_hasCompactSupport hc
  exact (hmem.comp_measurePreserving hF).sub (hmem.comp_measurePreserving hG)

/-- The compact Lipschitz composition step in Lemma 6.5, uniform over the entire
closed time interval. The convergence hypothesis is genuinely uniform in terminal
time, not a collection of fixed-time convergence-in-measure statements. -/
theorem uniform_composition_eLpNorm_toReal
    {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hconvergence : Compactness.UniformLocalInverseConvergence F G)
    (hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume)
    (hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume)
    {U : ℝ} (hU : 0 ≤ U)
    (hdisplacementF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U)
    (hdisplacementG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U)
    {g : Plane → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hc : HasCompactSupport g)
    {r : ℝ} (hr : 0 < r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (fun x ↦ g (F N t x) - g (G t x)) (ENNReal.ofReal r) volume).toReal < η := by
  obtain ⟨R₀, hR₀, hsupport⟩ := hc.isBounded.subset_ball_lt 0 (0 : Plane)
  let R : ℝ := R₀ + U
  have hR : 0 < R := by dsimp [R]; linarith
  let μ : Measure Plane := (volume : Measure Plane).restrict (Metric.ball 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg.continuous
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  intro η hη
  let T : ℝ := η ^ r / 2
  have hT : 0 < T := div_pos (Real.rpow_pos_of_pos hη r) (by norm_num)
  have hsmall_cont : Continuous (fun ε : ℝ ↦ (μ univ).toReal * ((K : ℝ) * ε) ^ r) :=
    continuous_const.mul ((Real.continuous_rpow_const hr.le).comp (continuous_const.mul continuous_id))
  have hsmall : Tendsto (fun ε : ℝ ↦ (μ univ).toReal * ((K : ℝ) * ε) ^ r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, Real.zero_rpow hr.ne'] using
      (hsmall_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpositive : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεsmall⟩ := (hpositive.and (hsmall.eventually (gt_mem_nhds hT))).exists
  let B : ℝ := (2 * C) ^ r
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  let δ : ℝ := T / (B + 1)
  have hδ : 0 < δ := div_pos hT (by linarith)
  have hδeq : δ * (B + 1) = T := by dsimp [δ]; field_simp
  have hδsmall : δ * B < T := by nlinarith
  filter_upwards [hconvergence R hR ε hε δ hδ] with N hN
  intro t ht
  have hzeroF := composition_ae_zero_outside_ball_of_displacement hsupport (hdisplacementF N t ht)
  have hzeroG := composition_ae_zero_outside_ball_of_displacement hsupport (hdisplacementG t ht)
  have hzero : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R →
      g (F N t x) - g (G t x) = 0 := by
    filter_upwards [hzeroF, hzeroG] with x hx hy
    intro hout
    rw [hx hout, hy hout, sub_self]
  have hnorm := eLpNorm_eq_restrict_of_ae_zero_outside Metric.isOpen_ball.measurableSet hzero
    (ENNReal.ofReal r)
  have hestimate := eLpNorm_composition_difference_bound (μ := μ) (hF N t ht).measurable
    (hG t ht).measurable hg hC0 hC hε.le hr
  have hbad : MeasurableSet {x : Plane | ε < ‖F N t x - G t x‖} :=
    ((hF N t ht).measurable.sub (hG t ht).measurable).norm measurableSet_Ioi
  have hbad_measure : μ {x : Plane | ε < ‖F N t x - G t x‖} =
      (volume : Measure Plane) {x | x ∈ Metric.ball 0 R ∧ ε < ‖F N t x - G t x‖} := by
    rw [Measure.restrict_apply hbad]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  have hbad_small : (μ {x : Plane | ε < ‖F N t x - G t x‖}).toReal < δ := by
    apply ENNReal.toReal_lt_of_lt_ofReal
    rw [hbad_measure]
    exact hN t ht
  rw [hnorm]
  apply (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg hη.le hr).mp
  have hproduct : (μ {x : Plane | ε < ‖F N t x - G t x‖}).toReal * B ≤ δ * B :=
    mul_le_mul_of_nonneg_right hbad_small.le hB
  have hsum : (μ univ).toReal * ((K : ℝ) * ε) ^ r +
      (μ {x : Plane | ε < ‖F N t x - G t x‖}).toReal * (2 * C) ^ r < η ^ r := by
    change (μ univ).toReal * ((K : ℝ) * ε) ^ r +
      (μ {x : Plane | ε < ‖F N t x - G t x‖}).toReal * B < η ^ r
    dsimp [T] at hεsmall hδsmall
    linarith
  exact hestimate.2.trans_lt hsum

/-- The displacement hypotheses above are actual consequences of bounded-speed
RLFs, using their per-time measurable measure-preserving a.e. inverses. -/
theorem uniform_smooth_inverse_flow_composition_eLpNorm_toReal
    {u X F : ℕ → ℝ → Plane → Plane} {v Y G : ℝ → Plane → Plane}
    (hflow : ∀ N, Flow.IsInvertibleRegularLagrangianFlow (u N) (X N) (F N))
    (hlimit : Flow.IsInvertibleRegularLagrangianFlow v Y G)
    (hconvergence : Compactness.UniformLocalInverseConvergence F G)
    {U : ℝ} (hU : 0 ≤ U)
    (hspeed : ∀ N, ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖u N z.1 z.2‖ ≤ U)
    (hlimit_speed : ∀ᵐ z ∂WeakEquation.spacetimeVolume, ‖v z.1 z.2‖ ≤ U)
    {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    {r : ℝ} (hr : 0 < r) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (fun x ↦ g (F N t x) - g (G t x)) (ENNReal.ofReal r) volume).toReal < η := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  have hF : ∀ N t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (F N t) volume volume :=
    fun N t ht ↦ ((hflow N).inverse_at t ht).inverse_measurePreserving
  have hG : ∀ t, t ∈ Icc (0 : ℝ) 1 → MeasurePreserving (G t) volume volume :=
    fun t ht ↦ (hlimit.inverse_at t ht).inverse_measurePreserving
  have hdispF : ∀ N t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖F N t x - x‖ ≤ U := by
    intro N t ht
    have hs := hspeed N
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hs
    filter_upwards [(hflow N).inverse_displacement_of_spacetime_ae_bound hU hs t ht] with x hx
    exact hx.trans (by nlinarith [ht.2])
  have hdispG : ∀ t, t ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ x ∂(volume : Measure Plane), ‖G t x - x‖ ≤ U := by
    intro t ht
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hlimit_speed
    filter_upwards [hlimit.inverse_displacement_of_spacetime_ae_bound hU hlimit_speed t ht] with x hx
    exact hx.trans (by nlinarith [ht.2])
  exact uniform_composition_eLpNorm_toReal hconvergence hF hG hU hdispF hdispG hK hc hr

/-- Triangle inequality for actual finite real seminorms, proved through their
genuine `Lp` quotient norms. -/
theorem eLpNorm_toReal_sub_triangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g h : Plane → ℝ} (hf : MemLp f p volume) (hg : MemLp g p volume)
    (hh : MemLp h p volume) :
    (eLpNorm (f - h) p volume).toReal ≤
      (eLpNorm (f - g) p volume).toReal + (eLpNorm (g - h) p volume).toReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] using
    dist_triangle (hf.toLp f) (hg.toLp g) (hh.toLp h)

/-- The quantitative rough-datum transfer inequality in Lemma 6.5. Every norm
is finite, and each approximation error retains its norm under the actual maps. -/
theorem composition_norm_transfer {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F G : Plane → Plane} (hF : MeasurePreserving F volume volume)
    (hG : MeasurePreserving G volume volume) {aN a g : Plane → ℝ}
    (haN : MemLp aN p volume) (ha : MemLp a p volume) (hg : MemLp g p volume) :
    (eLpNorm ((aN ∘ F) - (a ∘ G)) p volume).toReal ≤
      (eLpNorm (aN - a) p volume).toReal + 2 * (eLpNorm (a - g) p volume).toReal +
        (eLpNorm ((g ∘ F) - (g ∘ G)) p volume).toReal := by
  have hNF := haN.comp_measurePreserving hF
  have haF := ha.comp_measurePreserving hF
  have haG := ha.comp_measurePreserving hG
  have hgF := hg.comp_measurePreserving hF
  have hgG := hg.comp_measurePreserving hG
  have heN : eLpNorm ((aN ∘ F) - (a ∘ F)) p volume = eLpNorm (aN - a) p volume :=
    eLpNorm_comp_measurePreserving (haN.sub ha).aestronglyMeasurable hF
  have hea : eLpNorm ((a ∘ F) - (g ∘ F)) p volume = eLpNorm (a - g) p volume :=
    eLpNorm_comp_measurePreserving (ha.sub hg).aestronglyMeasurable hF
  have heg : eLpNorm ((g ∘ G) - (a ∘ G)) p volume = eLpNorm (a - g) p volume := by
    rw [eLpNorm_sub_comm a g]
    exact eLpNorm_comp_measurePreserving (hg.sub ha).aestronglyMeasurable hG
  have h₁ := eLpNorm_toReal_sub_triangle hp hNF haF haG
  have h₂ := eLpNorm_toReal_sub_triangle hp haF hgF haG
  have h₃ := eLpNorm_toReal_sub_triangle hp hgF hgG haG
  rw [heN] at h₁
  rw [hea] at h₂
  rw [heg] at h₃
  linarith

/-- One actual compact smooth function approximates a common-ball-supported
datum in both `L¹` and `L^q`. A fixed cutoff preserves the higher-exponent error;
finite-support exponent comparison proves the lower-exponent error for the same
chosen function. This is the simultaneous approximation used on source p. 66. -/
theorem exists_smooth_compact_approx_one_and_q
    {f : Plane → ℝ} {q R : ℝ} (hq : 1 ≤ q) (hR : 0 < R)
    (hf : MemLp f (ENNReal.ofReal q) volume)
    (hsupport : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball 0 R → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (eLpNorm (f - g) 1 volume).toReal < ε ∧
      (eLpNorm (f - g) (ENNReal.ofReal q) volume).toReal < ε := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqp : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  let χ : ContDiffBump (0 : Plane) := ⟨R, R + 1, hR, by linarith⟩
  let A : ℝ := ((volume : Measure Plane) (Metric.closedBall 0 (R + 1))).toReal ^ (1 - 1 / q)
  have hA : 0 ≤ A := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ : ℝ := ε / (A + 2)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδeq : δ * (A + 2) = ε := by dsimp [δ]; field_simp
  have hδsmall : δ < ε := by nlinarith [mul_nonneg hδ.le hA]
  have hδA : δ * A < ε := by nlinarith
  obtain ⟨h, hhcompact, hhsmooth, hhapprox⟩ := hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hqp hδ
  let g : Plane → ℝ := fun x ↦ χ x * h x
  have hgsmooth : ContDiff ℝ (⊤ : ℕ∞) g := χ.contDiff.mul hhsmooth
  have hgcompact : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hχf : ∀ᵐ x ∂(volume : Measure Plane), χ x * f x = f x := by
    filter_upwards [hsupport] with x hx
    by_cases hxs : x ∈ Metric.ball 0 R
    · rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxs), one_mul]
    · rw [hx hxs, mul_zero]
  have hcut : ∀ᵐ x ∂(volume : Measure Plane), ‖f x - g x‖ ≤ ‖f x - h x‖ := by
    filter_upwards [hχf] with x hx
    have heq : f x - g x = χ x * (f x - h x) := by dsimp [g]; rw [mul_sub, hx]
    rw [heq, norm_mul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    exact (mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)).trans_eq (one_mul _)
  have hqbound : eLpNorm (f - g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal δ :=
    (eLpNorm_mono_ae hcut).trans hhapprox
  have hqerror : (eLpNorm (f - g) (ENNReal.ofReal q) volume).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hqbound
  have hgzero : ∀ x : Plane, x ∉ Metric.closedBall 0 (R + 1) → g x = 0 := by
    intro x hx
    have hdist : R + 1 < dist x 0 := lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hx)
    have hχzero : χ x = 0 := χ.zero_of_le_dist hdist.le
    simp only [g, hχzero, zero_mul]
  have hfgzero : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall 0 (R + 1) →
      (f - g) x = 0 := by
    filter_upwards [hsupport] with x hx
    intro hout
    have hxs : x ∉ Metric.ball 0 R := fun hin ↦
      hout (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hin))
    change f x - g x = 0
    rw [hx hxs, hgzero x hout, sub_self]
  have hgq : MemLp g (ENNReal.ofReal q) volume := hgsmooth.continuous.memLp_of_hasCompactSupport hgcompact
  have hdown := eLpNorm_toReal_le_of_ae_zero_outside Metric.isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne hfgzero (hf.sub hgq) (p := 1) le_rfl hqp ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal hq0.le, one_div_one] at hdown
  change (eLpNorm (f - g) 1 volume).toReal ≤
    (eLpNorm (f - g) (ENNReal.ofReal q) volume).toReal * A at hdown
  refine ⟨g, hgsmooth, hgcompact, ?_, hqerror.trans_lt hδsmall⟩
  exact (hdown.trans (mul_le_mul_of_nonneg_right hqerror hA)).trans_lt hδA

end EulerLean.Euler
