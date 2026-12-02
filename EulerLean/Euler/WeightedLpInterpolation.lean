import EulerLean.Euler.CanonicalContinuity

/-!
# The literal weighted L¹/Lq interpolation used in the final passage

Source: Section6.4, PDF p.74. The Hölder factors are genuine real powers of
the norm. No support hypothesis is used in this module.
-/

namespace EulerLean.Euler

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem holderTriple_weighted_interpolation {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hrel : θ + (1 - θ) / q = 1 / p) :
    ENNReal.HolderTriple (ENNReal.ofReal (1 / θ)) (ENNReal.ofReal (q / (1 - θ)))
      (ENNReal.ofReal p) := by
  constructor
  have hb : 0 < 1 - θ := by linarith
  have hP : (ENNReal.ofReal (1 / θ))⁻¹ = ENNReal.ofReal θ := by
    rw [← ENNReal.ofReal_inv_of_pos (div_pos one_pos hθ)]
    congr 1
    field_simp
  have hQ : (ENNReal.ofReal (q / (1 - θ)))⁻¹ = ENNReal.ofReal ((1 - θ) / q) := by
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hq hb)]
    congr 1
    field_simp
  have hR : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 / p) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hp]
  rw [hP, hQ, hR, ← ENNReal.ofReal_add hθ.le (div_nonneg hb.le hq.le), hrel]

/-- Weighted interpolation from Hölder, with any admissible real interpolation weight. -/
theorem eLpNorm_weighted_interpolation {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p q θ : ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : 0 < p) (hq : 0 < q)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hrel : θ + (1 - θ) / q = 1 / p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm f 1 μ ^ θ *
      eLpNorm f (ENNReal.ofReal q) μ ^ (1 - θ) := by
  have hb : 0 < 1 - θ := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 / θ)) (ENNReal.ofReal (q / (1 - θ)))
      (ENNReal.ofReal p) := holderTriple_weighted_interpolation hp hq hθ hθ₁ hrel
  have hfm := (Real.continuous_rpow_const hθ.le).comp_aestronglyMeasurable hf.norm
  have hgm := (Real.continuous_rpow_const hb.le).comp_aestronglyMeasurable hf.norm
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (p := ENNReal.ofReal (1 / θ)) (q := ENNReal.ofReal (q / (1 - θ))) hfm hgm
    (fun a b : ℝ => a * b) 1
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
    (r := ENNReal.ofReal p)
  have hprod : (fun x => ‖f x‖ ^ θ * ‖f x‖ ^ (1 - θ)) = fun x => ‖f x‖ := by
    funext x
    by_cases hx : ‖f x‖ = 0
    · simp [hx, Real.zero_rpow hθ.ne', Real.zero_rpow hb.ne']
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)),
        show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have hP : ENNReal.ofReal (1 / θ) * ENNReal.ofReal θ = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hθ.le)]
    field_simp
    norm_num
  have hQ : ENNReal.ofReal (q / (1 - θ)) * ENNReal.ofReal (1 - θ) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (div_nonneg hq.le hb.le)]
    congr 1
    field_simp
  rw [hprod, eLpNorm_norm, eLpNorm_norm_rpow _ hθ, eLpNorm_norm_rpow _ hb,
    hP, hQ] at h
  simpa using h

/-- The manuscript's exact interpolation weight, for 1<p<q. -/
theorem source_interpolation_weight {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    let θ := (q - p) / (p * (q - 1))
    0 < θ ∧ θ < 1 ∧ θ + (1 - θ) / q = 1 / p := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hden : 0 < p * (q - 1) := mul_pos hp0 hqm
  dsimp only
  refine ⟨div_pos (sub_pos.mpr hpq) hden, ?_, ?_⟩
  · apply (div_lt_one hden).mpr
    nlinarith [mul_pos (sub_pos.mpr hp) hq0]
  · field_simp
    ring

/-- The literal real-norm weighted inequality of Section6.4, including finite
norm justification before toReal. -/
theorem eLpNorm_toReal_source_interpolation {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p q : ℝ}
    (hp : 1 < p) (hpq : p < q) (hf1 : MemLp f 1 μ) (hfq : MemLp f (ENNReal.ofReal q) μ) :
    let θ := (q - p) / (p * (q - 1))
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f 1 μ).toReal ^ θ * (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ (1 - θ) := by
  obtain ⟨hθ, hθ₁, hrel⟩ := source_interpolation_weight hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hb : 0 < 1 - (q - p) / (p * (q - 1)) := by linarith
  have hfin : eLpNorm f 1 μ ^ ((q - p) / (p * (q - 1))) *
      eLpNorm f (ENNReal.ofReal q) μ ^ (1 - (q - p) / (p * (q - 1))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.le hf1.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hb.le hfq.eLpNorm_ne_top)
  have h := ENNReal.toReal_mono hfin
    (eLpNorm_weighted_interpolation hf1.aestronglyMeasurable hp0 hq0 hθ hθ₁ hrel)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using h

/-- Both actual endpoint spaces give membership at the intermediate exponent. -/
theorem memLp_source_interpolation {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p q : ℝ}
    (hp : 1 < p) (hpq : p < q) (hf1 : MemLp f 1 μ) (hfq : MemLp f (ENNReal.ofReal q) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  obtain ⟨hθ, hθ₁, hrel⟩ := source_interpolation_weight hp hpq
  refine ⟨hf1.aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (eLpNorm_weighted_interpolation hf1.aestronglyMeasurable
    (by linarith : 0 < p) (by linarith : 0 < q) hθ hθ₁ hrel)
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ.le hf1.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hfq.eLpNorm_ne_top))

/-- The literal weighted inequality transfers strong convergence, without any
finite-support assumption. The exponents remain fixed before taking the limit. -/
theorem tendsto_eLpNorm_toReal_source_interpolation
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {l : Filter ι} {f : ι → α → E} {p q : ℝ}
    (hp : 1 < p) (hpq : p < q)
    (hf1 : ∀ i, MemLp (f i) 1 μ) (hfq : ∀ i, MemLp (f i) (ENNReal.ofReal q) μ)
    (h1 : Tendsto (fun i => (eLpNorm (f i) 1 μ).toReal) l (𝓝 0))
    (hqq : Tendsto (fun i => (eLpNorm (f i) (ENNReal.ofReal q) μ).toReal) l (𝓝 0)) :
    Tendsto (fun i => (eLpNorm (f i) (ENNReal.ofReal p) μ).toReal) l (𝓝 0) := by
  obtain ⟨hθ, hθ₁, _⟩ := source_interpolation_weight hp hpq
  have hb : 0 < 1 - (q - p) / (p * (q - 1)) := by linarith
  have ha := (Real.continuous_rpow_const hθ.le).tendsto 0 |>.comp h1
  have hbb := (Real.continuous_rpow_const hb.le).tendsto 0 |>.comp hqq
  have hsmall := ha.mul hbb
  simp only [Real.zero_rpow hθ.ne', Real.zero_rpow hb.ne', zero_mul] at hsmall
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun i => eLpNorm_toReal_source_interpolation hp hpq (hf1 i) (hfq i)) hsmall

/-- Strong continuity at the prescribed finite exponent follows by exactly the
source's L¹/Lq interpolation of time increments, including the p=q case. -/
theorem StrongLpPath.interpolate_one {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Plane → E} {μ : Measure Plane} {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) {hq₁ : 1 ≤ ENNReal.ofReal q}
    (hf1 : StrongLpPath f 1 le_rfl μ) (hfq : StrongLpPath f (ENNReal.ofReal q) hq₁ μ) :
    StrongLpPath f (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) μ := by
  rcases eq_or_lt_of_le hpq with heq | hlt
  · subst q
    exact hfq
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (f t) (ENNReal.ofReal p) μ :=
    memLp_source_interpolation hp hlt (hf1.memLp t ht) (hfq.memLp t ht)
  refine ⟨hm, continuous_iff_continuousAt.mpr ?_⟩
  intro t
  change Tendsto (fun s : Icc (0 : ℝ) 1 => (hm s s.2).toLp (f s))
    (𝓝 t) (𝓝 ((hm t t.2).toLp (f t)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := tendsto_eLpNorm_toReal_source_interpolation hp hlt
    (fun s : Icc (0 : ℝ) 1 => (hf1.memLp s s.2).sub (hf1.memLp t t.2))
    (fun s : Icc (0 : ℝ) 1 => (hfq.memLp s s.2).sub (hfq.memLp t t.2))
    (hf1.tendsto_eLpNorm_sub_toReal t) (hfq.tendsto_eLpNorm_sub_toReal t)
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using hlim

/-- The exact q=max(p,3) choice gives the required path at every realp>1,
with the same representative and no additional support hypothesis. -/
theorem StrongLpPath.of_max_three {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Plane → E} {μ : Measure Plane} {p : ℝ} (hp : 1 < p)
    (hf1 : StrongLpPath f 1 le_rfl μ)
    (hfq : StrongLpPath f (ENNReal.ofReal (max p 3))
      (one_le_ofReal_of_one_lt (hp.trans_le (le_max_left p 3))) μ) :
    StrongLpPath f (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) μ :=
  StrongLpPath.interpolate_one hp (le_max_left p 3) hf1 hfq

end EulerLean.Euler
