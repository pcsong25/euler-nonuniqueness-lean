import EulerLean.Euler.Invariants
import EulerLean.Euler.WeightedLpInterpolation
import EulerLean.Euler.CanonicalLogLipschitz

/-!
# Derived bounded-vorticity regularity of every Definition 1.1 evolution

These results apply to an arbitrary actual LagrangianEulerEvolution, not
only to the constructed bounded-data family. Its genuine measure-preserving
inverse flow and exact transport prove every norm invariance, including
the essential supremum. Initial boundedness and compact support give
actual finite membership at every exponent. No additional conclusion
fields, support bound at later times, or flow continuity is assumed.

For every finite target r>1, choose the genuine higher exponent q=r+1.
The already proved weighted L1/Lq interpolation applies to time increments.
Their higher norm is at most twice the actual conserved initial Lq norm;
the given strong L1 path therefore gives a strong Lr path of the same
specified vorticity representative. No strong L-infinity continuity or
uniqueness of Euler evolutions is claimed.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEvolutionLpRegularity

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {p : ℝ} {hp : 1 < p} {w₀ : Plane → ℝ}

/-- Only the initial compact support is used for this finite-measure
exponent comparison. The initial representative need not be continuous. -/
theorem initial_memLp (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) (r : ℝ≥0∞) :
    MemLp w₀ r volume :=
  hTop.mono_exponent_of_measure_support_ne_top
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hc.measure_lt_top.ne le_top

theorem memLp_vorticity (e : LagrangianEulerEvolution p hp w₀)
    (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) (r : ℝ≥0∞)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (e.vorticity t) r volume :=
  (Invariants.memLp_iff_at_every_time e.regularLagrangianFlow e.exactTransport r t ht).mpr
    (initial_memLp hTop hc r)

/-- Extended seminorms are conserved even if they are infinite; no
finite-norm conclusion from Theorem 1.2 is an input. -/
theorem eLpNorm_vorticity (e : LagrangianEulerEvolution p hp w₀) (h1 : MemLp w₀ 1 volume)
    (r : ℝ≥0∞) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (e.vorticity t) r volume = eLpNorm w₀ r volume :=
  Invariants.eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport h1.aestronglyMeasurable r t ht

theorem finite_norms (e : LagrangianEulerEvolution p hp w₀) (h1 : MemLp w₀ 1 volume) :
    ConservesInitiallyFiniteNorms e.vorticity w₀ := by
  intro r _ _
  exact eLpNorm_vorticity e h1 r

theorem casimirs (e : LagrangianEulerEvolution p hp w₀) : ConservesCasimirs e.vorticity w₀ := by
  intro B hB
  exact Invariants.casimirs_at_every_time e.regularLagrangianFlow e.exactTransport B hB

/-- Finiteness of the actual initial essential supremum is used before
taking its real value. Exceptional spatial sets may depend on time. -/
theorem ae_top_bound (e : LagrangianEulerEvolution p hp w₀) (hTop : MemLp w₀ ⊤ volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(volume : Measure Plane), ‖e.vorticity t x‖ ≤ (eLpNorm w₀ ⊤ volume).toReal := by
  have hm := Invariants.memLp_and_eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport hTop t ht
  simpa only [hm.2] using norm_ae_le_eLpNorm_top_toReal hm.1

theorem strongLp_ofReal_gt_one (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    {r : ℝ} (hr : 1 < r) :
    StrongLpPath e.vorticity (ENNReal.ofReal r) (one_le_ofReal_of_one_lt hr) volume := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_of_one_lt hr⟩
  let q := r + 1
  have hrq : r < q := lt_add_one r
  have hq1 : 1 ≤ ENNReal.ofReal q := one_le_ofReal_of_one_lt (hr.trans hrq)
  have hq0 := initial_memLp hTop hc (ENNReal.ofReal q)
  let Q := (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal
  let θ := (q - r) / (r * (q - 1))
  obtain ⟨hθ, hθ1, _⟩ := source_interpolation_weight hr hrq
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (e.vorticity t) (ENNReal.ofReal r) volume :=
    memLp_vorticity e hTop hc _ t ht
  have hmq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (e.vorticity t) (ENNReal.ofReal q) volume :=
    memLp_vorticity e hTop hc _ t ht
  refine ⟨hm, continuous_iff_continuousAt.mpr ?_⟩
  intro t
  change Tendsto (fun s : Icc (0 : ℝ) 1 => (hm s s.2).toLp (e.vorticity s))
    (𝓝 t) (𝓝 ((hm t t.2).toLp (e.vorticity t)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff (s : Icc (0 : ℝ) 1) :
      (eLpNorm (fun x => e.vorticity s x - e.vorticity t x) (ENNReal.ofReal q) volume).toReal ≤ 2 * Q := by
    have hb := eLpNorm_sub_le (hmq s s.2).aestronglyMeasurable (hmq t t.2).aestronglyMeasurable hq1
    rw [eLpNorm_vorticity e h1 _ s s.2, eLpNorm_vorticity e h1 _ t t.2] at hb
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq0.eLpNorm_ne_top, hq0.eLpNorm_ne_top⟩) hb
    simpa only [ENNReal.toReal_add hq0.eLpNorm_ne_top hq0.eLpNorm_ne_top, two_mul, Q, Pi.sub_def] using hh
  have hsmall : Tendsto (fun s : Icc (0 : ℝ) 1 =>
      (eLpNorm (fun x => e.vorticity s x - e.vorticity t x) 1 volume).toReal ^ θ * (2 * Q) ^ (1 - θ))
      (𝓝 t) (𝓝 0) := by
    have ha := (Real.continuous_rpow_const hθ.le).tendsto 0 |>.comp
      (e.vorticity_l1.tendsto_eLpNorm_sub_toReal t)
    simpa only [Real.zero_rpow hθ.ne', zero_mul, Function.comp_def, θ] using
      ha.mul_const ((2 * Q) ^ (1 - θ))
  have hlim : Tendsto (fun s : Icc (0 : ℝ) 1 =>
      (eLpNorm (fun x => e.vorticity s x - e.vorticity t x) (ENNReal.ofReal r) volume).toReal)
      (𝓝 t) (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hsmall
    intro s
    have hb := eLpNorm_toReal_source_interpolation hr hrq
      ((e.vorticity_l1.memLp s s.2).sub (e.vorticity_l1.memLp t t.2)) ((hmq s s.2).sub (hmq t t.2))
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (hdiff s) (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using hlim

/-- The endpoint r=1 is the given path; every larger finite real exponent
is a proved interpolation upgrade for the same representative. -/
theorem strongLp_ofReal (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    {r : ℝ} (hr : 1 ≤ r) :
    StrongLpPath e.vorticity (ENNReal.ofReal r)
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr) volume := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · subst r
    simpa only [ENNReal.ofReal_one] using e.vorticity_l1
  · exact strongLp_ofReal_gt_one e h1 hTop hc hlt

theorem strongLp_finite (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrtop : r ≠ ⊤) : StrongLpPath e.vorticity r hr volume := by
  have hreal : 1 ≤ r.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) hrtop).mpr hr
  simpa only [ENNReal.ofReal_toReal hrtop] using strongLp_ofReal e h1 hTop hc hreal

theorem strongLp_three (e : LagrangianEulerEvolution p hp w₀)
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) (hc : HasCompactSupport w₀) :
    StrongLpPath e.vorticity 3 (by norm_num) volume := by
  simpa only [ENNReal.ofReal_ofNat] using
    strongLp_ofReal_gt_one e h1 hTop hc (by norm_num : (1 : ℝ) < 3)

end EulerLean.Euler.BoundedEvolutionLpRegularity
