import EulerLean.Euler.CanonicalSpatialRescaling
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Genuine spatial Lp scaling and continuity for (3.11)

The SAME actual representative is scaled by density d Gamma. Probability
components use Gamma=1; total vorticity uses its actual circulation Gamma.
The two-dimensional Jacobian gives the positive finite real norm factor
(d²/Gamma)*((d²)⁻¹)^((1/p).toReal), namely d^(2-2/p)/Gamma for finite
positive p and d²/Gamma at infinity. Exponent zero is also covered with
the primary eLpNorm convention.

Actual MemLp certificates precede every real-norm conversion. Linearity
and the genuine norm-of-differences identity transfer physical Lp-class
continuity to normalized classes on ANY topological parameter space.
No normalized path-continuity premise, time scaling or PDE claim is made.
-/

noncomputable section
namespace EulerLean.Euler.SpatialLpScaling

open Set Filter MeasureTheory CanonicalSpatialRescaling
open scoped ENNReal Topology

def normFactor (d Γ : ℝ) (p : ℝ≥0∞) : ℝ :=
  (d ^ 2 / Γ) * ((d ^ 2)⁻¹) ^ ((1 / p).toReal)

theorem normFactor_pos {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (p : ℝ≥0∞) :
    0 < normFactor d Γ p :=
  mul_pos (div_pos (sq_pos_of_pos hd) hΓ)
    (Real.rpow_pos_of_pos (inv_pos.mpr (sq_pos_of_pos hd)) _)

theorem normFactor_one {d : ℝ} (hd : 0 < d) (Γ : ℝ) : normFactor d Γ 1 = Γ⁻¹ := by
  simp only [normFactor, div_one, ENNReal.toReal_one, Real.rpow_one]
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul]

theorem normFactor_top (d Γ : ℝ) : normFactor d Γ ⊤ = d ^ 2 / Γ := by
  simp only [normFactor, ENNReal.div_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]

theorem map_dilation {d : ℝ} (hd : 0 < d) :
    Measure.map (fun x : Plane => d • x) volume = ENNReal.ofReal ((d ^ 2)⁻¹) • volume := by
  simpa only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd))] using
    Measure.map_addHaar_smul (volume : Measure Plane) hd.ne'

theorem memLp_comp_dilation {d : ℝ} (hd : 0 < d) {ω : Plane → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p volume) : MemLp (fun x : Plane => ω (d • x)) p volume := by
  have hm : MemLp ω p (Measure.map (fun x : Plane => d • x) volume) := by
    rw [map_dilation hd]
    exact hω.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (by fun_prop)

theorem memLp_density {d : ℝ} (hd : 0 < d) (Γ : ℝ) {ω : Plane → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p volume) : MemLp (density d Γ ω) p volume :=
  (memLp_comp_dilation hd hω).const_mul (d ^ 2 / Γ)

theorem eLpNorm_comp_dilation {d : ℝ} (hd : 0 < d) {ω : Plane → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p volume) :
    eLpNorm (fun x : Plane => ω (d • x)) p volume =
      (ENNReal.ofReal ((d ^ 2)⁻¹)) ^ ((1 / p).toReal) * eLpNorm ω p volume := by
  have hm : MemLp ω p (Measure.map (fun x : Plane => d • x) volume) := by
    rw [map_dilation hd]
    exact hω.smul_measure ENNReal.ofReal_ne_top
  calc
    _ = eLpNorm ω p (Measure.map (fun x : Plane => d • x) volume) :=
      (eLpNorm_map_measure hm.aestronglyMeasurable (by fun_prop)).symm
    _ = _ := by
      rw [map_dilation hd, eLpNorm_smul_measure_of_ne_zero
        (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos hd))))]
      rfl

theorem eLpNorm_density {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {ω : Plane → ℝ} {p : ℝ≥0∞} (hω : MemLp ω p volume) :
    eLpNorm (density d Γ ω) p volume = ENNReal.ofReal (normFactor d Γ p) * eLpNorm ω p volume := by
  change eLpNorm ((d ^ 2 / Γ) • (fun x : Plane => ω (d • x))) p volume = _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (div_nonneg (sq_nonneg d) hΓ.le),
    eLpNorm_comp_dilation hd hω, normFactor,
    ENNReal.ofReal_mul (div_nonneg (sq_nonneg d) hΓ.le),
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (sq_pos_of_pos hd))]
  ring

/-- Normalized membership and finiteness accompany the exact REAL norm
formula; no infinite eLpNorm is silently converted to zero. -/
theorem finite_real_norm {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {ω : Plane → ℝ} {p : ℝ≥0∞} (hω : MemLp ω p volume) :
    MemLp (density d Γ ω) p volume ∧
      (eLpNorm (density d Γ ω) p volume).toReal =
        normFactor d Γ p * (eLpNorm ω p volume).toReal := by
  refine ⟨memLp_density hd Γ hω, ?_⟩
  rw [eLpNorm_density hd hΓ hω, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (normFactor_pos hd hΓ p).le]

theorem density_sub (d Γ : ℝ) (f g : Plane → ℝ) :
    density d Γ (f - g) = density d Γ f - density d Γ g := by
  funext x
  simp only [density, Pi.sub_apply, mul_sub]

theorem norm_toLp_sub_density {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Plane → ℝ}
    (hf : MemLp f p volume) (hg : MemLp g p volume) :
    ‖(memLp_density hd Γ hf).toLp (density d Γ f) -
      (memLp_density hd Γ hg).toLp (density d Γ g)‖ =
      normFactor d Γ p * ‖hf.toLp f - hg.toLp g‖ := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp, ← MemLp.toLp_sub, Lp.norm_toLp]
  rw [← density_sub]
  exact (finite_real_norm hd hΓ (hf.sub hg)).2

/-- A fixed spatial scale transfers actual strong Lp classes over an
arbitrary parameter space, including all original physical endpoints. -/
theorem continuous_toLp_density {α : Type*} [TopologicalSpace α]
    {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ω : α → Plane → ℝ} (hω : ∀ t, MemLp (ω t) p volume)
    (hc : by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t => (hω t).toLp (ω t))) :
    by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t => (memLp_density hd Γ (hω t)).toLp (density d Γ (ω t))) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (((hc.tendsto t).sub_const ((hω t).toLp (ω t))).norm).const_mul (normFactor d Γ p)
  simp only [sub_self, norm_zero, mul_zero] at h
  exact h.congr' (Eventually.of_forall fun s => (norm_toLp_sub_density hd hΓ (hω s) (hω t)).symm)

end EulerLean.Euler.SpatialLpScaling
