import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.Compactness
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Strong Lp downgrade on a common essential support

Source: the choice `q = max(p,3)` and strong convergence in Section 6.1,
PDF pp. 63–67. A common finite-measure support gives the genuine finite-measure
Lp estimate. Support is only an a.e. property at each time; the specified
representative is retained. This proves neither a support bound nor compactness.
-/

namespace EulerLean.Euler

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Essential support suffices for restriction of the actual representative norm. -/
theorem eLpNorm_eq_restrict_of_ae_zero_outside
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {s : Set α} (hs : MeasurableSet s)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  have heq : s.indicator f =ᵐ[μ] f := by
    filter_upwards [hf] with x hx
    by_cases hxs : x ∈ s
    · simp only [indicator_of_mem hxs]
    · simp only [indicator_of_notMem hxs, hx hxs]
  exact (eLpNorm_congr_ae heq).symm.trans (eLpNorm_indicator_eq_eLpNorm_restrict hs)

/-- Exponent downgrade uses only finite essential support, with no pointwise support claim. -/
theorem memLp_mono_exponent_of_ae_zero_outside
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {s : Set α} {p q : ℝ≥0∞}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hfq : MemLp f q μ) (hpq : p ≤ q) :
    MemLp f p μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  refine ⟨hfq.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_restrict_of_ae_zero_outside hs hf]
  exact ((hfq.restrict s).mono_exponent hpq).eLpNorm_lt_top

/-- The extended-real estimate is established before any conversion to a real norm. -/
theorem eLpNorm_le_of_ae_zero_outside
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {s : Set α} {p q : ℝ≥0∞}
    (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hfm : AEStronglyMeasurable f μ) (hpq : p ≤ q) :
    eLpNorm f p μ ≤ eLpNorm f q μ * μ s ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [eLpNorm_eq_restrict_of_ae_zero_outside hs hf p,
    eLpNorm_eq_restrict_of_ae_zero_outside hs hf q]
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hfm.restrict

/-- Finite-measure exponent comparison for the finite real norm, with the entire
right hand side proved finite before applying `ENNReal.toReal_mono`. -/
theorem eLpNorm_toReal_le_of_ae_zero_outside
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {s : Set α} {p q : ℝ≥0∞}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hfq : MemLp f q μ)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) :
    (eLpNorm f p μ).toReal ≤
      (eLpNorm f q μ).toReal * (μ s).toReal ^ (1 / p.toReal - 1 / q.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hpqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hpr hpqr)
  have hfinite : eLpNorm f q μ * μ s ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hfq.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hμs)
  have h := ENNReal.toReal_mono hfinite
    (eLpNorm_le_of_ae_zero_outside hs hf hfq.aestronglyMeasurable hpq)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using h

/-- A fixed finite essential support transfers convergence along any filter. -/
theorem tendsto_eLpNorm_toReal_mono_exponent_of_ae_zero_outside
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {l : Filter ι} {μ : Measure α} {f : ι → α → E} {s : Set α} {p q : ℝ≥0∞}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (hfs : ∀ i, ∀ᵐ x ∂μ, x ∉ s → f i x = 0)
    (hfq : ∀ i, MemLp (f i) q μ) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (hlim : Tendsto (fun i => (eLpNorm (f i) q μ).toReal) l (𝓝 0)) :
    Tendsto (fun i => (eLpNorm (f i) p μ).toReal) l (𝓝 0) := by
  have hsmall := hlim.mul_const ((μ s).toReal ^ (1 / p.toReal - 1 / q.toReal))
  simp only [zero_mul] at hsmall
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun i => eLpNorm_toReal_le_of_ae_zero_outside hs hμs (hfs i) (hfq i) hp hpq hq) hsmall

/-- A strong higher-exponent path with one common essential support is strongly
continuous at the lower exponent, for the very same specified representative. -/
theorem StrongLpPath.mono_exponent_of_ae_zero_outside
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    {μ : Measure Plane} {s : Set Plane} {p q : ℝ≥0∞} {hq₁ : 1 ≤ q}
    (hf : StrongLpPath f q hq₁ μ) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (hfs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂μ, x ∉ s → f t x = 0) :
    StrongLpPath f p hp μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (f t) p μ :=
    memLp_mono_exponent_of_ae_zero_outside hs hμs (hfs t ht) (hf.memLp t ht) hpq
  refine ⟨hm, continuous_iff_continuousAt.mpr ?_⟩
  intro t
  change Tendsto (fun r : Icc (0 : ℝ) 1 => (hm r r.2).toLp (f r))
    (𝓝 t) (𝓝 ((hm t t.2).toLp (f t)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsupport (r : Icc (0 : ℝ) 1) :
      ∀ᵐ x ∂μ, x ∉ s → f r x - f t x = 0 := by
    filter_upwards [hfs r r.2, hfs t t.2] with x hr ht
    intro hx
    rw [hr hx, ht hx, sub_self]
  have hlim := tendsto_eLpNorm_toReal_mono_exponent_of_ae_zero_outside hs hμs hsupport
    (fun r : Icc (0 : ℝ) 1 => (hf.memLp r r.2).sub (hf.memLp t t.2)) hp hpq hq
    (hf.tendsto_eLpNorm_sub_toReal t)
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using hlim

/-- The actual common ball delivered by flow support is enough for strong downgrade. -/
theorem StrongLpPath.mono_exponent_of_ae_ball
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    {p q : ℝ≥0∞} {hq₁ : 1 ≤ q} (hf : StrongLpPath f q hq₁ volume)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) (R : ℝ)
    (hfs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball 0 R → f t x = 0) : StrongLpPath f p hp volume :=
  hf.mono_exponent_of_ae_zero_outside hp hpq hq measurableSet_ball measure_ball_ne_top hfs

/-- For each prescribed real p>1, the construction exponent max(p,3) supplies
the requested strong Lp path. This does not quantify one datum over all p. -/
theorem StrongLpPath.of_max_three_of_ae_ball
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    {p : ℝ} (hp : 1 < p)
    (hf : StrongLpPath f (ENNReal.ofReal (max p 3))
      (one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3)
        (le_max_right p 3))) volume) (R : ℝ)
    (hfs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball 0 R → f t x = 0) :
    StrongLpPath f (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume :=
  hf.mono_exponent_of_ae_ball (one_le_ofReal_of_one_lt hp)
    (ENNReal.ofReal_le_ofReal (le_max_left p 3)) ENNReal.ofReal_ne_top R hfs

end EulerLean.Euler

namespace EulerLean.Compactness

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Uniform convergence of the actual Lp paths downgrades with one common index
bound for every physical time, retaining every representative and only a.e. support. -/
theorem UniformStrongLpConvergence.mono_exponent_of_ae_zero_outside
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → Plane → E} {g : ℝ → Plane → E}
    {μ : Measure Plane} {s : Set Plane} {p q : ℝ≥0∞} {hq₁ : 1 ≤ q}
    (h : UniformStrongLpConvergence f g q hq₁ μ)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (hfs : ∀ N t, t ∈ Icc (0 : ℝ) 1 → ∀ᵐ x ∂μ, x ∉ s → f N t x = 0)
    (hgs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂μ, x ∉ s → g t x = 0) :
    UniformStrongLpConvergence f g p hp μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq₁⟩
  refine ⟨fun N => (h.sequence_path N).mono_exponent_of_ae_zero_outside
    hp hpq hq hs hμs (hfs N),
    h.limit_path.mono_exponent_of_ae_zero_outside hp hpq hq hs hμs hgs, ?_⟩
  intro ε hε
  let K := (μ s).toReal ^ (1 / p.toReal - 1 / q.toReal) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Real.rpow_nonneg ENNReal.toReal_nonneg _) zero_lt_one
  filter_upwards [h.uniform (ε / K) (div_pos hε hK)] with N hN
  intro t ht
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  have hsupport : ∀ᵐ x ∂μ, x ∉ s → f N t x - g t x = 0 := by
    filter_upwards [hfs N t ht, hgs t ht] with x hf hg
    intro hx
    rw [hf hx, hg hx, sub_self]
  have hnormq := hN t ht
  rw [← MemLp.toLp_sub, Lp.norm_toLp] at hnormq
  calc
    (eLpNorm (f N t - g t) p μ).toReal ≤
        (eLpNorm (f N t - g t) q μ).toReal *
          (μ s).toReal ^ (1 / p.toReal - 1 / q.toReal) :=
      Euler.eLpNorm_toReal_le_of_ae_zero_outside hs hμs hsupport
        ((h.sequence_path N).memLp t ht |>.sub (h.limit_path.memLp t ht)) hp hpq hq
    _ ≤ (eLpNorm (f N t - g t) q μ).toReal * K :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg
    _ < ε := (mul_lt_mul_of_pos_right hnormq hK).trans_eq (div_mul_cancel₀ ε hK.ne')

theorem UniformStrongLpConvergence.mono_exponent_of_ae_ball
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → Plane → E} {g : ℝ → Plane → E}
    {p q : ℝ≥0∞} {hq₁ : 1 ≤ q} (h : UniformStrongLpConvergence f g q hq₁ volume)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) (R : ℝ)
    (hfs : ∀ N t, t ∈ Icc (0 : ℝ) 1 → ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball 0 R → f N t x = 0)
    (hgs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball 0 R → g t x = 0) : UniformStrongLpConvergence f g p hp volume :=
  h.mono_exponent_of_ae_zero_outside hp hpq hq measurableSet_ball measure_ball_ne_top hfs hgs

end EulerLean.Compactness
