import EulerLean.Vortex.GeneralPairs
import EulerLean.Vortex.OutgoingAsymptotics

/-!
# Quantitative bootstrap for the general outgoing four-vortex system

Source: Proposition 2.2, provisional inequalities (2.15), PDF pp. 15–16.
All rates here are rates of the full labeled field. No central symmetry or
conservation of the unweighted centroid is imposed. The signed-impulse
cancellation is available from `ConfigurationField`.

The final a priori theorems assume only explicit initial geometric margins
and an existing actual collision-free ODE interval. Deriving those margins
from the reference-section neighborhood, constructing nearby global orbits,
and proving the two-orbit comparison and exit map remain separate obligations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Vortex.NeighborBootstrap

open ConfigurationField GeneralPairs

/-- The source's exact provisional inequalities, in intrinsic pair coordinates. -/
def Provisional (K : ℝ) (e : Plane) (t : ℝ) (y : Configuration) : Prop :=
  (1 / 2 < ‖d₁ y‖ ∧ ‖d₁ y‖ < 2) ∧ (1 / 2 < ‖d₂ y‖ ∧ ‖d₂ y‖ < 2) ∧
    K + t < inner ℝ (q y) e ∧ |inner ℝ (q y) (perp e)| < (K + t) / 4

/-- The closed version is used only to justify the no-failure argument. -/
def WeakProvisional (K : ℝ) (e : Plane) (t : ℝ) (y : Configuration) : Prop :=
  (1 / 2 ≤ ‖d₁ y‖ ∧ ‖d₁ y‖ ≤ 2) ∧ (1 / 2 ≤ ‖d₂ y‖ ∧ ‖d₂ y‖ ≤ 2) ∧
    K + t ≤ inner ℝ (q y) e ∧ |inner ℝ (q y) (perp e)| ≤ (K + t) / 4

theorem Provisional.weaken {K t : ℝ} {e : Plane} {y : Configuration}
    (h : Provisional K e t y) : WeakProvisional K e t y :=
  ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.1.le, h.2.1.2.le⟩, h.2.2.1.le, h.2.2.2.le⟩

/-- Uniform separation of the four arguments in the general pair equations. -/
theorem pair_arguments {Q d f : Plane} {H : ℝ} (hH : 4 ≤ H) (hQ : H ≤ ‖Q‖)
    (hd : ‖d‖ ≤ 2) (hf : ‖f‖ ≤ 2) :
    H / 2 ≤ ‖Q‖ ∧ H / 2 ≤ ‖Q + (d - f) / 2‖ ∧ H / 2 ≤ ‖Q - (d - f) / 2‖ ∧
      H / 2 ≤ ‖Q + (d + f) / 2‖ ∧ H / 2 ≤ ‖Q - (d + f) / 2‖ := by
  have ha : ‖(d - f) / 2‖ ≤ 2 := by
    rw [norm_div]
    norm_num
    linarith [norm_sub_le d f]
  have hb : ‖(d + f) / 2‖ ≤ 2 := by
    rw [norm_div]
    norm_num
    linarith [norm_add_le d f]
  have hpa := norm_sub_le (Q + (d - f) / 2) ((d - f) / 2)
  have hma := norm_add_le (Q - (d - f) / 2) ((d - f) / 2)
  have hpb := norm_sub_le (Q + (d + f) / 2) ((d + f) / 2)
  have hmb := norm_add_le (Q - (d + f) / 2) ((d + f) / 2)
  rw [add_sub_cancel_right] at hpa hpb
  rw [sub_add_cancel] at hma hmb
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The actual general pair rates have uniform cubic and quadratic decay. -/
theorem pair_rate_bounds {Q d f : Plane} {H : ℝ} (hH : 4 ≤ H) (hQ : H ≤ ‖Q‖)
    (hd : ‖d‖ ≤ 2) (hf : ‖f‖ ≤ 2) :
    ‖vectorRate Q d f‖ ≤ 128 / H ^ 3 ∧ ‖midpointCorrection Q d f‖ ≤ 16 / H ^ 2 := by
  have hHpos : 0 < H := by linarith
  have hhalf : 0 < H / 2 := by linarith
  obtain ⟨hQ', hpa, hma, hpb, hmb⟩ := pair_arguments hH hQ hd hf
  have ha : ‖(d - f) / 2‖ ≤ 2 := by
    rw [norm_div]
    norm_num
    linarith [norm_sub_le d f]
  have hb : ‖(d + f) / 2‖ ≤ 2 := by
    rw [norm_div]
    norm_num
    linarith [norm_add_le d f]
  constructor
  · calc
      ‖vectorRate Q d f‖ ≤ 2 * (‖(d - f) / 2‖ ^ 2 + ‖(d + f) / 2‖ ^ 2) / (H / 2) ^ 3 :=
        norm_vectorRate_le hhalf hQ' hpa hma hpb hmb
      _ ≤ 16 / (H / 2) ^ 3 := div_le_div_of_nonneg_right
        (by nlinarith [norm_nonneg ((d - f) / 2), norm_nonneg ((d + f) / 2)])
        (pow_nonneg hhalf.le 3)
      _ = 128 / H ^ 3 := by field_simp; ring
  · calc
      ‖midpointCorrection Q d f‖ ≤ (‖(d - f) / 2‖ + ‖(d + f) / 2‖) / (H / 2) ^ 2 :=
        norm_midpointCorrection_le hhalf hpa hma hpb hmb
      _ ≤ 4 / (H / 2) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 16 / H ^ 2 := by field_simp; ring

/-- Before a provisional failure the full field has the source's decay;
these are estimates for actual field components, not assumed reduced laws. -/
theorem provisional_field_bounds {K t : ℝ} {e : Plane} {y : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hy : WeakProvisional K e t y) :
    ‖d₁ (field y)‖ ≤ 128 / (K + t) ^ 3 ∧
      ‖d₂ (field y)‖ ≤ 128 / (K + t) ^ 3 ∧
        ‖q (field y) + kernel (d₁ y) - kernel (d₂ y)‖ ≤ 32 / (K + t) ^ 2 := by
  have hH : 4 ≤ K + t := by linarith
  have hinner : inner ℝ (q y) e ≤ ‖q y‖ := by
    simpa only [he, mul_one] using real_inner_le_norm (q y) e
  have hQ : K + t ≤ ‖q y‖ := hy.2.2.1.trans hinner
  have hQneg : K + t ≤ ‖-q y‖ := by simpa only [norm_neg] using hQ
  have hfirst := pair_rate_bounds hH hQ hy.1.2 hy.2.1.2
  have hsecond := pair_rate_bounds hH hQneg hy.2.1.2 hy.1.2
  refine ⟨by rw [d₁_field]; exact hfirst.1, by rw [d₂_field]; exact hsecond.1, ?_⟩
  have heq : q (field y) + kernel (d₁ y) - kernel (d₂ y) =
      midpointCorrection (q y) (d₁ y) (d₂ y) - midpointCorrection (-q y) (d₂ y) (d₁ y) := by
    rw [q_field]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hfirst.2 hsecond.2).trans_eq (by ring))

/-- The same bounds hold for genuine derivatives of all three pair coordinates. -/
theorem provisional_derivatives {y : ℝ → Configuration} {K t : ℝ} {e : Plane}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hp : WeakProvisional K e t (y t))
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => d₁ (y s)) (d₁ (field (y t))) t ∧
      HasDerivAt (fun s => d₂ (y s)) (d₂ (field (y t))) t ∧
      HasDerivAt (fun s => q (y s)) (q (field (y t))) t ∧
      ‖d₁ (field (y t))‖ ≤ 128 / (K + t) ^ 3 ∧
      ‖d₂ (field (y t))‖ ≤ 128 / (K + t) ^ 3 ∧
      ‖q (field (y t)) + kernel (d₁ (y t)) - kernel (d₂ (y t))‖ ≤ 32 / (K + t) ^ 2 := by
  refine ⟨?_, ?_, ?_, provisional_field_bounds hK ht he hp⟩
  · simpa only [d₁_field] using GeneralPairs.hasDerivAt_d₁ hy
  · simpa only [d₂_field] using GeneralPairs.hasDerivAt_d₂ hy
  · simpa only [q_field] using GeneralPairs.hasDerivAt_q hy

theorem norm_perp (e : Plane) : ‖perp e‖ = ‖e‖ := by simp [perp]

theorem inner_self_perp (e : Plane) : inner ℝ e (perp e) = 0 := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, perp_re, perp_im]
  ring

theorem kernel_perp_of_unit {e : Plane} (he : ‖e‖ = 1) : kernel (perp e) = -e := by
  simp [kernel, Complex.normSq_eq_norm_sq, norm_perp, he]

/-- Closeness to the fixed opposite unit vectors gives strict improvement of
both pair lengths, independently of the moving midpoint coordinates. -/
theorem pair_norm_improvement {d e : Plane} (he : ‖e‖ = 1)
    (hd : ‖d - perp e‖ ≤ 1 / 128) : 3 / 4 < ‖d‖ ∧ ‖d‖ < 5 / 4 := by
  have h := abs_norm_sub_norm_le d (perp e)
  rw [norm_perp, he] at h
  have ha := abs_le.mp (h.trans hd)
  constructor <;> linarith

/-- Once the vector changes are small, the actual full relative-midpoint
velocity is within 1/8 of 2e. No centroid constraint is used. -/
theorem relative_velocity_improvement {K t : ℝ} {e : Plane} {y : Configuration}
    (hK : 128 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hp : WeakProvisional K e t y)
    (h₁ : ‖d₁ y - perp e‖ ≤ 1 / 128) (h₂ : ‖d₂ y - -perp e‖ ≤ 1 / 128) :
    ‖q (field y) - (e + e)‖ ≤ 1 / 8 := by
  have hpunit : ‖perp e‖ = 1 := (norm_perp e).trans he
  have hk₁ := norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hp.1.1
    (by rw [hpunit]; norm_num : 1 / 2 ≤ ‖perp e‖)
  have hk₂ := norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hp.2.1.1
    (by rw [norm_neg, hpunit]; norm_num : 1 / 2 ≤ ‖-perp e‖)
  have hk₁' : ‖kernel (d₁ y) - kernel (perp e)‖ ≤ 1 / 32 := by
    norm_num at hk₁
    linarith
  have hk₂' : ‖kernel (d₂ y) - kernel (-perp e)‖ ≤ 1 / 32 := by
    norm_num at hk₂
    simp only [kernel_neg, sub_neg_eq_add]
    simp only [sub_neg_eq_add] at h₂
    linarith
  have hmutual : ‖-kernel (d₁ y) + kernel (d₂ y) - (e + e)‖ ≤ 1 / 16 := by
    have heq : -kernel (d₁ y) + kernel (d₂ y) - (e + e) =
        -(kernel (d₁ y) - kernel (perp e)) + (kernel (d₂ y) - kernel (-perp e)) := by
      rw [kernel_neg, kernel_perp_of_unit he]
      ring
    rw [heq]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  have hH : 0 < K + t := by linarith
  have hcorrection := (provisional_field_bounds (by linarith : 16 ≤ K) ht he hp).2.2
  have hsmall : 32 / (K + t) ^ 2 ≤ 1 / 16 :=
    (div_le_iff₀ (sq_pos_of_pos hH)).mpr (by nlinarith)
  have heq : q (field y) - (e + e) =
      (q (field y) + kernel (d₁ y) - kernel (d₂ y)) +
        (-kernel (d₁ y) + kernel (d₂ y) - (e + e)) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith [hcorrection.trans hsmall])

/-- The source's improved longitudinal and transverse velocity inequalities. -/
theorem relative_components_improvement {e v : Plane} (he : ‖e‖ = 1)
    (hv : ‖v - (e + e)‖ ≤ 1 / 8) :
    3 / 2 ≤ inner ℝ v e ∧ |inner ℝ v (perp e)| ≤ 1 / 8 := by
  have hparallel := (abs_real_inner_le_norm (v - (e + e)) e).trans
    (by simpa only [he, mul_one] using hv)
  rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he] at hparallel
  have htransverse := (abs_real_inner_le_norm (v - (e + e)) (perp e)).trans
    (by simpa only [norm_perp, he, mul_one] using hv)
  rw [inner_sub_left, inner_add_left, inner_self_perp] at htransverse
  constructor
  · have := (abs_le.mp hparallel).1
    norm_num only [one_pow] at this
    linarith
  · simpa only [add_zero, sub_zero] using htransverse

/-- Integrating the cubic rate up to any finite stopped time gives a bound
independent of that endpoint. The tail integral is evaluated inside Lean. -/
theorem cubic_displacement {f v : ℝ → Plane} {K T : ℝ} (hK : 0 < K)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t) (hv : ContinuousOn v (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ 128 / (K + t) ^ 3) :
    ∀ t ∈ Icc 0 T, ‖f t - f 0‖ ≤ 64 / K ^ 2 := by
  have hmajor : IntegrableOn (fun s : ℝ => 128 / (K + s) ^ 3) (Ioi 0) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (OutgoingAsymptotics.integrable_decay (K := K) (s := 0) (n := 3)
        (by simpa using hK) (by norm_num)).const_mul 128
  have htotal : (∫ s in Ioi 0, 128 / (K + s) ^ 3) = 64 / K ^ 2 := by
    have heq : (fun s : ℝ => 128 / (K + s) ^ 3) =
        (fun s => 128 * (1 / (K + s) ^ 3)) := by funext s; ring
    rw [heq, integral_const_mul, OutgoingAsymptotics.integral_decay_three (by simpa using hK)]
    simp only [add_zero]
    field_simp
    ring
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hvint : IntervalIntegrable v volume 0 t := (hv.mono hsub).intervalIntegrable_of_Icc ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hsub ⟨hs.1.le, hs.2.le⟩)) hvint
  have hmajorint : IntervalIntegrable (fun s : ℝ => 128 / (K + s) ^ 3) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hmajor.mono_set Ioc_subset_Ioi_self)
  have hfinite := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun s hs => hbound s ⟨hs.1.le, hs.2.trans ht.2⟩) hmajorint
  have hsplit := intervalIntegral.integral_interval_add_Ioi hmajor
    (hmajor.mono_set (Ioi_subset_Ioi ht.1))
  have hnonneg : 0 ≤ ∫ s in Ioi t, 128 / (K + s) ^ 3 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < K + s := by have := (show t < s from hs); linarith [ht.1]
    positivity
  rw [hFTC] at hfinite
  rw [htotal] at hsplit
  linarith

/-- The vector closeness required in the velocity improvement is obtained
from the initial data, with a bound uniform in the stopped endpoint T. -/
theorem stopped_vector_closeness {y : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (hp : ∀ t ∈ Icc 0 T, WeakProvisional K e t (y t))
    (h₁ : ‖d₁ (y 0) - perp e‖ ≤ 1 / 256)
    (h₂ : ‖d₂ (y 0) - -perp e‖ ≤ 1 / 256) :
    ∀ t ∈ Icc 0 T, ‖d₁ (y t) - perp e‖ ≤ 1 / 128 ∧
      ‖d₂ (y t) - -perp e‖ ≤ 1 / 128 := by
  have hKpos : 0 < K := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : ContinuousAt (fun s => field (y s)) t :=
    (field_contDiffAt (hfree t ht)).continuousAt.comp (hy t ht).continuousAt
  have hc₁ : ContinuousOn (fun t => d₁ (field (y t))) (Icc 0 T) := by
    intro t ht
    exact (((continuous_apply 0).continuousAt.comp (hF t ht)).sub
      ((continuous_apply 2).continuousAt.comp (hF t ht))).continuousWithinAt
  have hc₂ : ContinuousOn (fun t => d₂ (field (y t))) (Icc 0 T) := by
    intro t ht
    exact (((continuous_apply 1).continuousAt.comp (hF t ht)).sub
      ((continuous_apply 3).continuousAt.comp (hF t ht))).continuousWithinAt
  have hd₁ := cubic_displacement hKpos
    (fun t ht => (provisional_derivatives (by linarith) ht.1 he (hp t ht) (hy t ht)).1) hc₁
    (fun t ht => (provisional_field_bounds (by linarith) ht.1 he (hp t ht)).1)
  have hd₂ := cubic_displacement hKpos
    (fun t ht => (provisional_derivatives (by linarith) ht.1 he (hp t ht) (hy t ht)).2.1) hc₂
    (fun t ht => (provisional_field_bounds (by linarith) ht.1 he (hp t ht)).2.1)
  have hsmall : 64 / K ^ 2 ≤ 1 / 256 :=
    (div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by nlinarith)
  intro t ht
  have htriangle₁ : ‖d₁ (y t) - perp e‖ ≤
      ‖d₁ (y t) - d₁ (y 0)‖ + ‖d₁ (y 0) - perp e‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (d₁ (y t) - d₁ (y 0)) (d₁ (y 0) - perp e)
  have htriangle₂ : ‖d₂ (y t) - -perp e‖ ≤
      ‖d₂ (y t) - d₂ (y 0)‖ + ‖d₂ (y 0) - -perp e‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (d₂ (y t) - d₂ (y 0)) (d₂ (y 0) - -perp e)
  constructor <;> linarith [hd₁ t ht, hd₂ t ht]

/-- Strict improvement on every finite interval on which the closed
provisional inequalities hold. All small vector changes are derived by
integrating the actual full ODE. The endpoint is arbitrary. -/
theorem stopped_improvement {y : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (hp : ∀ t ∈ Icc 0 T, WeakProvisional K e t (y t))
    (h₁ : ‖d₁ (y 0) - perp e‖ ≤ 1 / 256)
    (h₂ : ‖d₂ (y 0) - -perp e‖ ≤ 1 / 256)
    (hparallel₀ : 2 * K ≤ inner ℝ (q (y 0)) e)
    (htransverse₀ : |inner ℝ (q (y 0)) (perp e)| ≤ K / 8) :
    ∀ t ∈ Icc 0 T,
      (3 / 4 < ‖d₁ (y t)‖ ∧ ‖d₁ (y t)‖ < 5 / 4) ∧
      (3 / 4 < ‖d₂ (y t)‖ ∧ ‖d₂ (y t)‖ < 5 / 4) ∧
      3 / 2 ≤ inner ℝ (q (field (y t))) e ∧
      |inner ℝ (q (field (y t))) (perp e)| ≤ 1 / 8 ∧
      2 * K + 3 * t / 2 ≤ inner ℝ (q (y t)) e ∧
      |inner ℝ (q (y t)) (perp e)| ≤ K / 8 + t / 8 ∧ Provisional K e t (y t) := by
  have hclose := stopped_vector_closeness hK he hy hfree hp h₁ h₂
  have hvelocity (t : ℝ) (ht : t ∈ Icc 0 T) := relative_velocity_improvement hK ht.1 he
    (hp t ht) (hclose t ht).1 (hclose t ht).2
  have hcomponents (t : ℝ) (ht : t ∈ Icc 0 T) :=
    relative_components_improvement he (hvelocity t ht)
  have hq (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => q (y s)) (q (field (y t))) t :=
    (provisional_derivatives (by linarith) ht.1 he (hp t ht) (hy t ht)).2.2.1
  have hparallel (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => inner ℝ (q (y s)) e) (inner ℝ (q (field (y t))) e) t := by
    simpa only [inner_zero_right, zero_add] using (hq t ht).inner ℝ (hasDerivAt_const t e)
  have htransverse (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => inner ℝ (q (y s)) (perp e))
        (inner ℝ (q (field (y t))) (perp e)) t := by
    simpa only [inner_zero_right, zero_add] using
      (hq t ht).inner ℝ (hasDerivAt_const t (perp e))
  have hparallel_lower : ∀ t ∈ interior (Icc 0 T),
      3 / 2 ≤ deriv (fun s => inner ℝ (q (y s)) e) t := by
    intro t ht
    rw [(hparallel t (interior_subset ht)).deriv]
    exact (hcomponents t (interior_subset ht)).1
  have htransverse_bound : ∀ t ∈ Ico 0 T, ‖inner ℝ (q (field (y t))) (perp e)‖ ≤ 1 / 8 := by
    intro t ht
    simpa only [Real.norm_eq_abs] using (hcomponents t (Ico_subset_Icc_self ht)).2
  have hpargrowth := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hparallel t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hparallel t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    hparallel_lower
  have htranschange := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (htransverse t ht).hasDerivWithinAt)
    htransverse_bound
  intro t ht
  have hlen₁ := pair_norm_improvement he (hclose t ht).1
  have hlen₂ := pair_norm_improvement (e := -e) (by simpa only [norm_neg] using he)
    (by simpa only [perp_neg] using (hclose t ht).2)
  have hpg := hpargrowth 0 ⟨le_rfl, hT⟩ t ht ht.1
  have htg := htranschange t ht
  simp only [sub_zero, Real.norm_eq_abs] at htg
  have hta := abs_add_le (inner ℝ (q (y t)) (perp e) - inner ℝ (q (y 0)) (perp e))
    (inner ℝ (q (y 0)) (perp e))
  rw [sub_add_cancel] at hta
  have hpar : 2 * K + 3 * t / 2 ≤ inner ℝ (q (y t)) e := by linarith
  have htrans : |inner ℝ (q (y t)) (perp e)| ≤ K / 8 + t / 8 := by linarith
  have hprov : Provisional K e t (y t) :=
    ⟨⟨by linarith [hlen₁.1], by linarith [hlen₁.2]⟩,
      ⟨by linarith [hlen₂.1], by linarith [hlen₂.2]⟩,
      by linarith [ht.1], by linarith [ht.1]⟩
  exact ⟨hlen₁, hlen₂, (hcomponents t ht).1, (hcomponents t ht).2, hpar, htrans, hprov⟩

/-- The closed provisional region in time and the full configuration space. -/
theorem weak_region_isClosed (K : ℝ) (e : Plane) :
    IsClosed {p : ℝ × Configuration | WeakProvisional K e p.1 p.2} := by
  have hd₁ : Continuous (fun p : ℝ × Configuration => ‖d₁ p.2‖) := by unfold d₁; fun_prop
  have hd₂ : Continuous (fun p : ℝ × Configuration => ‖d₂ p.2‖) := by unfold d₂; fun_prop
  have hq : Continuous (fun p : ℝ × Configuration => q p.2) := by unfold q m₁ m₂; fun_prop
  have hH : Continuous (fun p : ℝ × Configuration => K + p.1) := continuous_const.add continuous_fst
  unfold WeakProvisional
  exact ((isClosed_le continuous_const hd₁).inter (isClosed_le hd₁ continuous_const)).inter
    (((isClosed_le continuous_const hd₂).inter (isClosed_le hd₂ continuous_const)).inter
      ((isClosed_le hH (hq.inner continuous_const)).inter
        (isClosed_le (hq.inner continuous_const).abs (hH.div_const 4))))

theorem provisional_region_isOpen (K : ℝ) (e : Plane) :
    IsOpen {p : ℝ × Configuration | Provisional K e p.1 p.2} := by
  have hd₁ : Continuous (fun p : ℝ × Configuration => ‖d₁ p.2‖) := by unfold d₁; fun_prop
  have hd₂ : Continuous (fun p : ℝ × Configuration => ‖d₂ p.2‖) := by unfold d₂; fun_prop
  have hq : Continuous (fun p : ℝ × Configuration => q p.2) := by unfold q m₁ m₂; fun_prop
  have hH : Continuous (fun p : ℝ × Configuration => K + p.1) := continuous_const.add continuous_fst
  unfold Provisional
  exact ((isOpen_lt continuous_const hd₁).inter (isOpen_lt hd₁ continuous_const)).inter
    (((isOpen_lt continuous_const hd₂).inter (isOpen_lt hd₂ continuous_const)).inter
      ((isOpen_lt hH (hq.inner continuous_const)).inter
        (isOpen_lt (hq.inner continuous_const).abs (hH.div_const 4))))

/-- No provisional inequality can fail on an existing actual finite solution
interval. There is no assumption that any future bootstrap holds: continuous
induction supplies the closed bounds, and the ODE strictly improves them. -/
theorem no_failure {y : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (h₁ : ‖d₁ (y 0) - perp e‖ ≤ 1 / 256)
    (h₂ : ‖d₂ (y 0) - -perp e‖ ≤ 1 / 256)
    (hparallel₀ : 2 * K ≤ inner ℝ (q (y 0)) e)
    (htransverse₀ : |inner ℝ (q (y 0)) (perp e)| ≤ K / 8) :
    ∀ t ∈ Icc 0 T, Provisional K e t (y t) := by
  let s : Set ℝ := {t | WeakProvisional K e t (y t)}
  have hlen₁ := pair_norm_improvement he (h₁.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 128))
  have hlen₂ := pair_norm_improvement (e := -e) (by simpa only [norm_neg] using he)
    (by simpa only [perp_neg] using h₂.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 128))
  have hzero : (0 : ℝ) ∈ s := by
    change WeakProvisional K e 0 (y 0)
    dsimp only [WeakProvisional]
    simp only [add_zero]
    exact ⟨⟨by linarith [hlen₁.1], by linarith [hlen₁.2]⟩,
      ⟨by linarith [hlen₂.1], by linarith [hlen₂.2]⟩, by linarith, by linarith⟩
  have hclosed : IsClosed (s ∩ Icc 0 T) := by
    have hc : ContinuousOn (fun t => (t, y t)) (Icc 0 T) :=
      continuousOn_id.prodMk (HasDerivAt.continuousOn hy)
    have hh := hc.preimage_isClosed_of_isClosed isClosed_Icc (weak_region_isClosed K e)
    change IsClosed (Icc 0 T ∩ s) at hh
    simpa only [inter_comm] using hh
  have hall : Icc 0 T ⊆ s := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hzero
    intro t ht hpast
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2.le
    have himproved := stopped_improvement hK he ht.1
      (fun v hv => hy v (hsub hv)) (fun v hv => hfree v (hsub hv))
      (fun v hv => hpast hv) h₁ h₂ hparallel₀ htransverse₀
    have hstrict : Provisional K e t (y t) :=
      (himproved t ⟨ht.1, le_rfl⟩).2.2.2.2.2.2
    have hc : ContinuousAt (fun v => (v, y v)) t :=
      continuousAt_id.prodMk (hy t ⟨ht.1, ht.2.le⟩).continuousAt
    have hev : ∀ᶠ v in 𝓝 t, Provisional K e v (y v) :=
      hc ((provisional_region_isOpen K e).mem_nhds hstrict)
    exact mem_nhdsWithin_of_mem_nhds (hev.mono fun v hv => hv.weaken)
  have himproved := stopped_improvement hK he hT hy hfree (fun t ht => hall ht)
    h₁ h₂ hparallel₀ htransverse₀
  exact fun t ht => (himproved t ht).2.2.2.2.2.2

/-- All quantitative improvements, now with initial hypotheses only. -/
theorem improvements_from_initial {y : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (h₁ : ‖d₁ (y 0) - perp e‖ ≤ 1 / 256)
    (h₂ : ‖d₂ (y 0) - -perp e‖ ≤ 1 / 256)
    (hparallel₀ : 2 * K ≤ inner ℝ (q (y 0)) e)
    (htransverse₀ : |inner ℝ (q (y 0)) (perp e)| ≤ K / 8) :
    ∀ t ∈ Icc 0 T,
      (3 / 4 < ‖d₁ (y t)‖ ∧ ‖d₁ (y t)‖ < 5 / 4) ∧
      (3 / 4 < ‖d₂ (y t)‖ ∧ ‖d₂ (y t)‖ < 5 / 4) ∧
      3 / 2 ≤ inner ℝ (q (field (y t))) e ∧
      |inner ℝ (q (field (y t))) (perp e)| ≤ 1 / 8 ∧
      2 * K + 3 * t / 2 ≤ inner ℝ (q (y t)) e ∧
      |inner ℝ (q (y t)) (perp e)| ≤ K / 8 + t / 8 ∧ Provisional K e t (y t) := by
  have hp := no_failure hK he hT hy hfree h₁ h₂ hparallel₀ htransverse₀
  exact stopped_improvement hK he hT hy hfree (fun t ht => (hp t ht).weaken)
    h₁ h₂ hparallel₀ htransverse₀

/-- The provisional region itself gives a genuine uniform lower bound on
every interaction distance in the full four-label field. -/
theorem provisional_separation {K t : ℝ} {e : Plane} {y : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hp : WeakProvisional K e t y) :
    ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y i - y j‖ := by
  have hH : 4 ≤ K + t := by linarith
  have hinner : inner ℝ (q y) e ≤ ‖q y‖ := by
    simpa only [he, mul_one] using real_inner_le_norm (q y) e
  have hQ : K + t ≤ ‖q y‖ := hp.2.2.1.trans hinner
  have hargs := pair_arguments hH hQ hp.1.2 hp.2.1.2
  have h01eq : y 0 - y 1 = q y + (d₁ y - d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have h03eq : y 0 - y 3 = q y + (d₁ y + d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have h21eq : y 2 - y 1 = q y - (d₁ y + d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have h23eq : y 2 - y 3 = q y - (d₁ y - d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have h01 : (1 / 2 : ℝ) ≤ ‖y 0 - y 1‖ := by rw [h01eq]; linarith [hargs.2.1]
  have h03 : (1 / 2 : ℝ) ≤ ‖y 0 - y 3‖ := by rw [h03eq]; linarith [hargs.2.2.2.1]
  have h21 : (1 / 2 : ℝ) ≤ ‖y 2 - y 1‖ := by rw [h21eq]; linarith [hargs.2.2.2.2]
  have h23 : (1 / 2 : ℝ) ≤ ‖y 2 - y 3‖ := by rw [h23eq]; linarith [hargs.2.2.1]
  have h02 : (1 / 2 : ℝ) ≤ ‖y 0 - y 2‖ := hp.1.1
  have h13 : (1 / 2 : ℝ) ≤ ‖y 1 - y 3‖ := hp.2.1.1
  have h10 : (1 / 2 : ℝ) ≤ ‖y 1 - y 0‖ := by rw [norm_sub_rev]; exact h01
  have h30 : (1 / 2 : ℝ) ≤ ‖y 3 - y 0‖ := by rw [norm_sub_rev]; exact h03
  have h12 : (1 / 2 : ℝ) ≤ ‖y 1 - y 2‖ := by rw [norm_sub_rev]; exact h21
  have h32 : (1 / 2 : ℝ) ≤ ‖y 3 - y 2‖ := by rw [norm_sub_rev]; exact h23
  have h20 : (1 / 2 : ℝ) ≤ ‖y 2 - y 0‖ := by rw [norm_sub_rev]; exact h02
  have h31 : (1 / 2 : ℝ) ≤ ‖y 3 - y 1‖ := by rw [norm_sub_rev]; exact h13
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption

end EulerLean.Vortex.NeighborBootstrap
