import EulerLean.Euler.WeightedLpInterpolation
import EulerLean.Euler.Compactness

/-!
# Uniform-in-time convergence by the manuscript's weighted interpolation

Source: Section6.4, PDF p.74. One index controls every physical time. This
uses the literal L¹/Lq inequality and does not assume a common support.
-/

namespace EulerLean.Compactness

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Interpolate genuine uniform strong paths, with exactly the same
representatives and the separate p=q identity case. -/
theorem UniformStrongLpConvergence.interpolate_one
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → Plane → E} {g : ℝ → Plane → E} {μ : Measure Plane}
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) {hq₁ : 1 ≤ ENNReal.ofReal q}
    (h1 : UniformStrongLpConvergence f g 1 le_rfl μ)
    (hqq : UniformStrongLpConvergence f g (ENNReal.ofReal q) hq₁ μ) :
    UniformStrongLpConvergence f g (ENNReal.ofReal p)
      (Euler.one_le_ofReal_of_one_lt hp) μ := by
  rcases eq_or_lt_of_le hpq with heq | hlt
  · subst q
    exact hqq
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨Euler.one_le_ofReal_of_one_lt hp⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq₁⟩
  refine ⟨fun N => Euler.StrongLpPath.interpolate_one hp hpq (h1.sequence_path N) (hqq.sequence_path N),
    Euler.StrongLpPath.interpolate_one hp hpq h1.limit_path hqq.limit_path, ?_⟩
  intro ε hε
  obtain ⟨hθ, hθ₁, _⟩ := Euler.source_interpolation_weight hp hlt
  have hb : 0 < 1 - (q - p) / (p * (q - 1)) := by linarith
  filter_upwards [h1.uniform ε hε, hqq.uniform ε hε] with N hN1 hNq
  intro t ht
  have hn1 := hN1 t ht
  have hnq := hNq t ht
  rw [← MemLp.toLp_sub, Lp.norm_toLp] at hn1 hnq ⊢
  have h1mem := (h1.sequence_path N).memLp t ht |>.sub (h1.limit_path.memLp t ht)
  have hqmem := (hqq.sequence_path N).memLp t ht |>.sub (hqq.limit_path.memLp t ht)
  apply (Euler.eLpNorm_toReal_source_interpolation hp hlt h1mem hqmem).trans_lt
  have ha := Real.rpow_lt_rpow ENNReal.toReal_nonneg hn1 hθ
  have hbb := Real.rpow_le_rpow ENNReal.toReal_nonneg hnq.le hb.le
  calc
    _ ≤ (eLpNorm (f N t - g t) 1 μ).toReal ^ ((q - p) / (p * (q - 1))) *
        ε ^ (1 - (q - p) / (p * (q - 1))) :=
      mul_le_mul_of_nonneg_left hbb (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    _ < ε ^ ((q - p) / (p * (q - 1))) * ε ^ (1 - (q - p) / (p * (q - 1))) :=
      mul_lt_mul_of_pos_right ha (Real.rpow_pos_of_pos hε _)
    _ = ε := by
      rw [← Real.rpow_add hε,
        show (q - p) / (p * (q - 1)) + (1 - (q - p) / (p * (q - 1))) = 1 by ring,
        Real.rpow_one]

end EulerLean.Compactness
