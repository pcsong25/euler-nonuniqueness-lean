import EulerLean.Euler.BoundedEulerSupport
import EulerLean.Euler.CanonicalFarIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder

/-!
# Actual global L4 continuity of the constructed canonical field

A common integrable fourth-power majorant is proved from the genuine
uniform speed and the actual canonical 1/|x| far field, using the common
essential support ball. Primary mathlib dominated convergence then gives
continuity of the actual L4 quotient classes at every physical time,
including the endpoints. Actual L4×L4→L2 Hölder continuity gives all real
linear-coordinate products as genuine strong L2 paths.

No Lp-continuity or far-field bound is assumed in the constructed-field
wrappers. The initial data and actual regularized family discharge these
inputs. No joint representative of a pressure, L3 pressure estimate,
momentum equation or Euler uniqueness is asserted here.
-/

noncomputable section

namespace EulerLean.Euler.BoundedEulerGlobalL4Continuity

open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology

/-- Joint continuity and an actual integrable fourth-power majorant give
actual global L4 classes and their strong continuity, rather than only
local Lp continuity. -/
theorem strongLp_four_of_dominated_norm {u : ℝ → Plane → Plane} {g : Plane → ℝ}
    (hc : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => u p.1 p.2))
    (hgi : Integrable (fun x : Plane => g x ^ 4) volume)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ g x) :
    StrongLpPath u 4 (by norm_num) volume := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hslice (t : Icc (0 : ℝ) 1) : Continuous (u t) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (u t) 4 volume := by
    apply (integrable_norm_rpow_iff (hslice ⟨t, ht⟩).aestronglyMeasurable
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mp
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    apply hgi.mono' ((hslice ⟨t, ht⟩).norm.pow 4).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖‖u t x‖ ^ 4‖ ≤ g x ^ 4
      simpa only [norm_pow, norm_norm] using
        pow_le_pow_left₀ (norm_nonneg _) (hbound t ht x) 4
  refine ⟨hm, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s : Icc (0 : ℝ) 1 => (hm s s.2).toLp (u s))
    (𝓝 t) (𝓝 ((hm t t.2).toLp (u t)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hD (s : Icc (0 : ℝ) 1) (x : Plane) :
      ‖u s x - u t x‖ ^ 4 ≤ 16 * g x ^ 4 := by
    have hnorm : ‖u s x - u t x‖ ≤ 2 * g x :=
      (norm_sub_le _ _).trans (by linarith [hbound s s.2 x, hbound t t.2 x])
    calc
      ‖u s x - u t x‖ ^ 4 ≤ (2 * g x) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
      _ = 16 * g x ^ 4 := by ring
  have hI : ContinuousAt (fun s : Icc (0 : ℝ) 1 => ∫ x : Plane, ‖u s x - u t x‖ ^ 4) t := by
    apply continuousAt_of_dominated (bound := fun x => 16 * g x ^ 4)
    · exact Eventually.of_forall fun s => ((hslice s).sub (hslice t)).norm.pow 4 |>.aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
        simpa only [norm_pow, norm_norm] using hD s x
    · exact hgi.const_mul 16
    · exact Eventually.of_forall fun x =>
        ((hc.comp (continuous_id.prodMk (continuous_const (y := x)))).sub
          (continuous_const (y := u t x))).norm.pow 4 |>.continuousAt
  have hzero : Tendsto (fun s : Icc (0 : ℝ) 1 => ∫ x : Plane, ‖u s x - u t x‖ ^ 4)
      (𝓝 t) (𝓝 0) := by simpa using hI.tendsto
  have hroot := hzero.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)
  convert hroot using 1
  funext s
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  have heq := eLpNorm_toReal_eq_integral_rpow (s := (4 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using (hm s s.2).sub (hm t t.2))
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat, Pi.sub_apply] using heq

/-- A fixed near/far norm majorant; its fourth power is genuinely integrable. -/
def normMajorant (U M S : ℝ) (x : Plane) : ℝ :=
  if ‖x‖ ≤ S then U else 2 * M / ‖x‖

theorem integrable_normMajorant_four (U M : ℝ) {S : ℝ} (hS : 0 < S) :
    Integrable (fun x : Plane => normMajorant U M S x ^ 4) volume := by
  have hnear : IntegrableOn (fun _ : Plane => U ^ 4) (Metric.closedBall 0 S) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hnear' : IntegrableOn (fun x : Plane => normMajorant U M S x ^ 4)
      (Metric.closedBall 0 S) volume := hnear.congr (by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hxS : ‖x‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    simp only [normMajorant, hxS, ↓reduceIte])
  have hfar := (CanonicalFarIntegrability.integral_norm_inv_four_exterior hS).1.const_mul ((2 * M) ^ 4)
  have hfar' : IntegrableOn (fun x : Plane => normMajorant U M S x ^ 4)
      (Metric.closedBall (0 : Plane) S)ᶜ volume := by
    have hset : (Metric.closedBall (0 : Plane) S)ᶜ = {x : Plane | S < ‖x‖} := by
      ext x
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq]
    rw [hset]
    apply hfar.congr
    filter_upwards [ae_restrict_mem (measurable_norm measurableSet_Ioi)] with x hx
    simp only [normMajorant, not_le.mpr hx, ↓reduceIte, div_eq_mul_inv, mul_pow, inv_pow]
  simpa only [union_compl_self, integrableOn_univ] using hnear'.union hfar'

/-- Genuine Hölder continuity of L4 classes gives actual strong L2 paths
for every pair of real linear coordinates. No joint representative of an
unrelated Lp-valued output is asserted. -/
theorem strongLp_two_linear_product {u : ℝ → Plane → Plane}
    (hu : StrongLpPath u 4 (by norm_num) volume) (l m : Plane →L[ℝ] ℝ) :
    StrongLpPath (fun t x => l (u t x) * m (u t x)) 2 (by norm_num) volume := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  let B : Plane →L[ℝ] Plane →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp l m
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      MemLp (fun x => l (u t x) * m (u t x)) 2 volume :=
    CanonicalFarIntegrability.memLp_two_linear_product_of_memLp_four (hu.memLp t ht) l m
  let f (t : Icc (0 : ℝ) 1) := (hu.memLp t t.2).toLp (u t)
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 => (B.holderL volume 4 4 2) (f t) (f t)) :=
    ((B.holderL volume 4 4 2).continuous.comp hu.continuous).clm_apply hu.continuous
  refine ⟨hm, hcont.congr fun t => ?_⟩
  apply Lp.ext
  have hholder : ((B.holderL volume 4 4 2) (f t) (f t) : Plane → ℝ) =ᵐ[volume]
      fun x => B (f t x) (f t x) := B.coeFn_holder (f t) (f t)
  filter_upwards [hholder, (hu.memLp t t.2).coeFn_toLp, (hm t t.2).coeFn_toLp] with x hB hfu hp
  rw [hB, hfu, hp]
  rfl

section Construction

variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

include h1 hTop hsupport hX

/-- The constructed canonical field has global strong L4 continuity using
only the source q/M/R bounds; its common norm majorant is derived from
the actual support and the actual canonical far-field integral. -/
theorem strongLp_four_field_of_initial_lq_bound {q : ℝ} (hq : 2 < q) {M : ℝ}
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    StrongLpPath (BoundedEulerFlow.field w₀ R X) 4 (by norm_num) volume := by
  let Q := BoundedEulerSupport.supportRadius q M R
  let S := CanonicalGlobalLp.splittingRadius Q
  let U := BoundedEulerSupport.lqSpeed q M
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  have hSQ : 2 * Q ≤ S := le_max_right _ _
  have hF := (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1
  have hparam : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => BoundedEulerFlow.field w₀ R X p.1 p.2) :=
    hF.comp_continuous (f := fun p : Icc (0 : ℝ) 1 × Plane => ((p.1 : ℝ), p.2)) hparam
      (fun p => ⟨p.1.2, mem_univ _⟩)
  apply strongLp_four_of_dominated_norm hc (integrable_normMajorant_four U M hS)
  intro t ht x
  by_cases hx : ‖x‖ ≤ S
  · simpa only [normMajorant, hx, ↓reduceIte] using
      BoundedEulerSupport.field_speed_of_initial_lq_bound h1 hTop hsupport hX hq hM t ht x
  · rw [normMajorant, if_neg hx, field_eq_canonicalVelocity h1 hTop hsupport hX t ht x]
    have hxp : 0 < ‖x‖ := hS.trans (lt_of_not_ge hx)
    have hmass : (eLpNorm (vorticity w₀ R X t) 1 volume).toReal ≤ M :=
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
        (BoundedEulerSupport.norm_sum_vorticity_le h1 hTop hsupport hX hM t ht)
    exact (CanonicalGlobalLp.norm_canonicalVelocity_le_far
      (memLp_vorticity h1 hTop hsupport hX 1 t ht)
      (BoundedEulerSupport.support_of_initial_lq_bound h1 hTop hsupport hX hq hM t ht)
      hxp (hSQ.trans (lt_of_not_ge hx).le)).2.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass (by norm_num)) (norm_nonneg x))

/-- No analytic norm bound is an extra input to the actual constructed
transport: q=3 and the genuine initial norms supply it. -/
theorem strongLp_four_field :
    StrongLpPath (BoundedEulerFlow.field w₀ R X) 4 (by norm_num) volume :=
  strongLp_four_field_of_initial_lq_bound h1 hTop hsupport hX (q := 3) (by norm_num) le_rfl

theorem strongLp_two_linear_product_field (l m : Plane →L[ℝ] ℝ) :
    StrongLpPath (fun t x => l (BoundedEulerFlow.field w₀ R X t x) *
      m (BoundedEulerFlow.field w₀ R X t x)) 2 (by norm_num) volume :=
  strongLp_two_linear_product (strongLp_four_field h1 hTop hsupport hX) l m

end Construction

/-- The actual family is constructed from initial data before the strong
L4 and quadratic L2 conclusions; none of those conclusions is assumed. -/
theorem exists_globalL4_transport {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0) :
    ∃ X : ℕ → ℝ → C(Labels R, Plane),
      (∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) ∧
      StrongLpPath (BoundedEulerFlow.field w₀ R X) 4 (by norm_num) volume ∧
      ∀ l m : Plane →L[ℝ] ℝ, StrongLpPath (fun t x => l (BoundedEulerFlow.field w₀ R X t x) *
        m (BoundedEulerFlow.field w₀ R X t x)) 2 (by norm_num) volume := by
  choose X hX using fun n : ℕ => RegularizedEuler.exists_on_label_ball h1 hTop hsupport n
  exact ⟨X, hX, strongLp_four_field h1 hTop hsupport hX,
    strongLp_two_linear_product_field h1 hTop hsupport hX⟩

end EulerLean.Euler.BoundedEulerGlobalL4Continuity
