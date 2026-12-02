import EulerLean.Vortex.NeighborComparison

/-!
# Integrated comparison for the outgoing scattering direction

Source: Proposition 2.2, PDF p.16. Finite-interval maxima of the vector
difference and the relative-midpoint difference divided by K+t implement
the source's weighted absorption. Their bounds are independent of the
finite endpoint.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Vortex.ExitMap

open ConfigurationField GeneralPairs NeighborComparison

/-- The numerical absorption of the two weighted finite-interval maxima. -/
theorem absorb_maxima {K D W D₀ Q₀ : ℝ} (hK : 1024 ≤ K) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hQ₀ : 0 ≤ Q₀)
    (hDbound : D ≤ D₀ + (192 * D + 768 * W) / K ^ 2)
    (hWbound : W ≤ Q₀ + 5 * D + 128 * W / K ^ 2) :
    D ≤ 2 * D₀ + Q₀ ∧ W ≤ 20 * D₀ + 12 * Q₀ := by
  have hKpos : 0 < K := by linarith
  have hcoeffW : 128 / K ^ 2 ≤ 1 / 2 := (div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by nlinarith)
  have hWsmall : 128 * W / K ^ 2 ≤ W / 2 := by
    calc
      _ = (128 / K ^ 2) * W := by ring
      _ ≤ (1 / 2) * W := mul_le_mul_of_nonneg_right hcoeffW hW
      _ = W / 2 := by ring
  have hWfirst : W ≤ 2 * Q₀ + 10 * D := by linarith
  have hDsecond : D ≤ D₀ + (7872 * D + 1536 * Q₀) / K ^ 2 := by
    calc
      D ≤ D₀ + (192 * D + 768 * W) / K ^ 2 := hDbound
      _ ≤ D₀ + (192 * D + 768 * (2 * Q₀ + 10 * D)) / K ^ 2 := by gcongr
      _ = D₀ + (7872 * D + 1536 * Q₀) / K ^ 2 := by ring
  have hcoeffD : 7872 / K ^ 2 ≤ 1 / 2 := (div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by nlinarith)
  have hcoeffQ : 1536 / K ^ 2 ≤ 1 / 2 := (div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by nlinarith)
  have hDsmall : 7872 * D / K ^ 2 ≤ D / 2 := by
    calc
      _ = (7872 / K ^ 2) * D := by ring
      _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hcoeffD hD
      _ = D / 2 := by ring
  have hQsmall : 1536 * Q₀ / K ^ 2 ≤ Q₀ / 2 := by
    calc
      _ = (1536 / K ^ 2) * Q₀ := by ring
      _ ≤ (1 / 2) * Q₀ := mul_le_mul_of_nonneg_right hcoeffQ hQ₀
      _ = Q₀ / 2 := by ring
  rw [add_div] at hDsecond
  constructor <;> linarith

/-- Integrating an actual derivative bound by a constant plus an integrable
power tail. The tail identity is supplied by the proved power integrals at
the two uses below, never assumed in a source-facing comparison theorem. -/
theorem norm_bound_from_decay {f v : ℝ → Plane} {K T A B J : ℝ} {n : ℕ}
    (hK : 0 < K) (hB : 0 ≤ B) (hn : 1 < n)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (v t) t) (hv : ContinuousOn v (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ A + B / (K + t) ^ n)
    (hI : (∫ s in Ioi 0, 1 / (K + s) ^ n) = J) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ ‖f 0‖ + A * t + B * J := by
  have hmajor : IntegrableOn (fun s : ℝ => B / (K + s) ^ n) (Ioi 0) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (OutgoingAsymptotics.integrable_decay (K := K) (s := 0) (n := n)
        (by simpa using hK) hn).const_mul B
  have htotal : (∫ s in Ioi 0, B / (K + s) ^ n) = B * J := by
    have heq : (fun s : ℝ => B / (K + s) ^ n) = (fun s => B * (1 / (K + s) ^ n)) := by
      funext s
      ring
    rw [heq, integral_const_mul, hI]
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hvint : IntervalIntegrable v volume 0 t := (hv.mono hsub).intervalIntegrable_of_Icc ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hsub ⟨hs.1.le, hs.2.le⟩)) hvint
  have hmajorint : IntervalIntegrable (fun s : ℝ => B / (K + s) ^ n) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hmajor.mono_set Ioc_subset_Ioi_self)
  have hfinite := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun s hs => hbound s ⟨hs.1.le, hs.2.trans ht.2⟩)
    ((intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => A) volume 0 t).add hmajorint)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hmajor
    (hmajor.mono_set (Ioi_subset_Ioi ht.1))
  have hnonneg : 0 ≤ ∫ s in Ioi t, B / (K + s) ^ n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < K + s := by have := (show t < s from hs); linarith [ht.1]
    exact div_nonneg hB (pow_nonneg hspos.le n)
  rw [hFTC, intervalIntegral.integral_add intervalIntegrable_const hmajorint,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hfinite
  rw [htotal] at hsplit
  have htriangle := norm_add_le (f t - f 0) (f 0)
  rw [sub_add_cancel] at htriangle
  nlinarith

theorem rates_continuousOn {s : Set ℝ} {y : ℝ → Configuration}
    (hy : ∀ t ∈ s, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ s, y t ∈ ConfigurationField.collisionFree) :
    ContinuousOn (fun t => d₁ (field (y t))) s ∧
      ContinuousOn (fun t => d₂ (field (y t))) s ∧
      ContinuousOn (fun t => q (field (y t))) s := by
  have hF (t : ℝ) (ht : t ∈ s) : ContinuousAt (fun v => field (y v)) t :=
    (field_contDiffAt (hfree t ht)).continuousAt.comp (hy t ht).continuousAt
  have hr (t : ℝ) (ht : t ∈ s) (i : Fin 4) : ContinuousAt (fun v => field (y v) i) t :=
    (continuous_apply i).continuousAt.comp (hF t ht)
  exact ⟨fun t ht => ((hr t ht 0).sub (hr t ht 2)).continuousWithinAt,
    fun t ht => ((hr t ht 1).sub (hr t ht 3)).continuousWithinAt,
    fun t ht => (((hr t ht 0).add (hr t ht 2)).div_const (2 : ℂ)).sub
      (((hr t ht 1).add (hr t ht 3)).div_const (2 : ℂ)) |>.continuousWithinAt⟩

/-- Uniform finite-interval two-orbit comparison from actual ODEs and initial
margins. The bound is independent of T; the maxima used in its proof are
obtained by compactness of the existing trajectories. -/
theorem finite_comparison {y z : ℝ → Configuration} {K T : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (hT : 0 ≤ T) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Icc 0 T, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Icc 0 T, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Icc 0 T,
      vectorDistance (y t) (z t) ≤ 2 * vectorDistance (y 0) (z 0) + relativeMidpointDistance (y 0) (z 0) / K ∧
      relativeMidpointDistance (y t) (z t) / (K + t) ≤
        20 * vectorDistance (y 0) (z 0) + 12 * (relativeMidpointDistance (y 0) (z 0) / K) := by
  have hKpos : 0 < K := by linarith
  have hcomp := comparison_from_initial (by linarith : 128 ≤ K) hT he hy hz hyfree hzfree hy₀ hz₀
  let D : ℝ → ℝ := fun t => vectorDistance (y t) (z t)
  let Q : ℝ → ℝ := fun t => relativeMidpointDistance (y t) (z t)
  let W : ℝ → ℝ := fun t => Q t / (K + t)
  have hH (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < K + t := hKpos.trans_le (le_add_of_nonneg_right ht.1)
  have hDc : ContinuousOn D (Icc 0 T) := fun t ht =>
    (((hcomp t ht).1.continuousAt.norm).add ((hcomp t ht).2.1.continuousAt.norm)).continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht =>
    (hcomp t ht).2.2.1.continuousAt.norm.continuousWithinAt
  have hWc : ContinuousOn W (Icc 0 T) :=
    hQc.div (continuousOn_const.add continuousOn_id) (fun t ht => ne_of_gt (hH t ht))
  obtain ⟨tD, htD, hmaxD⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hDc
  obtain ⟨tW, htW, hmaxW⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hWc
  let DM : ℝ := D tD
  let WM : ℝ := W tW
  have hDall : ∀ t ∈ Icc 0 T, D t ≤ DM := hmaxD
  have hWall : ∀ t ∈ Icc 0 T, W t ≤ WM := hmaxW
  have hDM : 0 ≤ DM := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hWM : 0 ≤ WM := div_nonneg (norm_nonneg _) (hH tW htW).le
  have hQall (t : ℝ) (ht : t ∈ Icc 0 T) : Q t ≤ (K + t) * WM := by
    have h := (div_le_iff₀ (hH t ht)).mp (hWall t ht)
    simpa only [mul_comm] using h
  let B : ℝ := 192 * DM + 768 * WM
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hv₁bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖d₁ (field (y t)) - d₁ (field (z t))‖ ≤ 0 + B / (K + t) ^ 3 := by
    have hHt := hH t ht
    have hDt := hDall t ht
    have hQt := hQall t ht
    calc
      _ ≤ 192 * D t / (K + t) ^ 3 + 768 * Q t / (K + t) ^ 4 := (hcomp t ht).2.2.2.1
      _ ≤ 192 * DM / (K + t) ^ 3 + 768 * ((K + t) * WM) / (K + t) ^ 4 := by gcongr
      _ = 0 + B / (K + t) ^ 3 := by dsimp only [B]; field_simp; ring
  have hv₂bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖d₂ (field (y t)) - d₂ (field (z t))‖ ≤ 0 + B / (K + t) ^ 3 := by
    have hHt := hH t ht
    have hDt := hDall t ht
    have hQt := hQall t ht
    calc
      _ ≤ 192 * D t / (K + t) ^ 3 + 768 * Q t / (K + t) ^ 4 := (hcomp t ht).2.2.2.2.1
      _ ≤ 192 * DM / (K + t) ^ 3 + 768 * ((K + t) * WM) / (K + t) ^ 4 := by gcongr
      _ = 0 + B / (K + t) ^ 3 := by dsimp only [B]; field_simp; ring
  have hvQbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖q (field (y t)) - q (field (z t))‖ ≤ 5 * DM + (128 * WM) / (K + t) ^ 2 := by
    have hHt := hH t ht
    have hDt := hDall t ht
    have hQt := hQall t ht
    calc
      _ ≤ 5 * D t + 128 * Q t / (K + t) ^ 3 := (hcomp t ht).2.2.2.2.2
      _ ≤ 5 * DM + 128 * ((K + t) * WM) / (K + t) ^ 3 := by gcongr
      _ = 5 * DM + (128 * WM) / (K + t) ^ 2 := by field_simp
  have hyc := rates_continuousOn hy hyfree
  have hzc := rates_continuousOn hz hzfree
  have hI₃ : (∫ s in Ioi 0, 1 / (K + s) ^ 3) = 1 / (2 * K ^ 2) := by
    simpa only [add_zero] using OutgoingAsymptotics.integral_decay_three (K := K) (s := 0) (by simpa using hKpos)
  have hI₂ : (∫ s in Ioi 0, 1 / (K + s) ^ 2) = 1 / K := by
    simpa only [add_zero] using OutgoingAsymptotics.integral_decay_two (K := K) (s := 0) (by simpa using hKpos)
  have hf₁ := norm_bound_from_decay hKpos hB (by norm_num : 1 < (3 : ℕ))
    (fun t ht => (hcomp t ht).1) (hyc.1.sub hzc.1) hv₁bound hI₃
  have hf₂ := norm_bound_from_decay hKpos hB (by norm_num : 1 < (3 : ℕ))
    (fun t ht => (hcomp t ht).2.1) (hyc.2.1.sub hzc.2.1) hv₂bound hI₃
  have hfQ := norm_bound_from_decay hKpos (by positivity : 0 ≤ 128 * WM) (by norm_num : 1 < (2 : ℕ))
    (fun t ht => (hcomp t ht).2.2.1) (hyc.2.2.sub hzc.2.2) hvQbound hI₂
  have hDineq (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ D 0 + B / K ^ 2 := by
    calc
      D t ≤ D 0 + 2 * (B * (1 / (2 * K ^ 2))) := by
        dsimp only [D, vectorDistance]
        linarith [hf₁ t ht, hf₂ t ht]
      _ = D 0 + B / K ^ 2 := by field_simp
  have hQineq (t : ℝ) (ht : t ∈ Icc 0 T) : Q t ≤ Q 0 + 5 * DM * t + 128 * WM / K := by
    apply (hfQ t ht).trans_eq
    dsimp only [Q, relativeMidpointDistance]
    ring
  have hQ₀ : 0 ≤ Q 0 := norm_nonneg _
  have hterm₀ : Q 0 ≤ (Q 0 / K) * (K + tW) := by
    calc
      Q 0 = (Q 0 / K) * K := by field_simp
      _ ≤ (Q 0 / K) * (K + tW) := mul_le_mul_of_nonneg_left
        (by linarith [htW.1]) (div_nonneg hQ₀ hKpos.le)
  have htermD : 5 * DM * tW ≤ (5 * DM) * (K + tW) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htermW : 128 * WM / K ≤ (128 * WM / K ^ 2) * (K + tW) := by
    calc
      _ = (128 * WM / K ^ 2) * K := by field_simp
      _ ≤ (128 * WM / K ^ 2) * (K + tW) :=
        mul_le_mul_of_nonneg_left (by linarith [htW.1]) (by positivity)
  have hWMineq : WM ≤ Q 0 / K + 5 * DM + 128 * WM / K ^ 2 := by
    change Q tW / (K + tW) ≤ _
    apply (div_le_iff₀ (hH tW htW)).mpr
    calc
      Q tW ≤ Q 0 + 5 * DM * tW + 128 * WM / K := hQineq tW htW
      _ ≤ (Q 0 / K) * (K + tW) + (5 * DM) * (K + tW) +
          (128 * WM / K ^ 2) * (K + tW) := by linarith
      _ = (Q 0 / K + 5 * DM + 128 * WM / K ^ 2) * (K + tW) := by ring
  have habs := absorb_maxima hK hDM hWM (div_nonneg hQ₀ hKpos.le) (hDineq tD htD) hWMineq
  exact fun t ht => ⟨(hDall t ht).trans habs.1, (hWall t ht).trans habs.2⟩

theorem provisional_on_Ici {y : ℝ → Configuration} {a K : ℝ} {e : Plane}
    (ha : a < 0) (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) :
    ∀ t ∈ Ici 0, NeighborBootstrap.Provisional K e t (y t) := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ioi a := fun s hs => ha.trans_le hs.1
  exact NeighborBootstrap.no_failure hK he ht (fun s hs => hy s (hsub hs))
    (fun s hs => hfree s (hsub hs)) hy₀.1 hy₀.2.1 hy₀.2.2.1 hy₀.2.2.2 t ⟨ht, le_rfl⟩

theorem global_comparison {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Ici 0,
      vectorDistance (y t) (z t) ≤ 2 * vectorDistance (y 0) (z 0) + relativeMidpointDistance (y 0) (z 0) / K ∧
      relativeMidpointDistance (y t) (z t) / (K + t) ≤
        20 * vectorDistance (y 0) (z 0) + 12 * (relativeMidpointDistance (y 0) (z 0) / K) := by
  intro t ht
  have hsa : Icc 0 t ⊆ Ioi a := fun s hs => ha.trans_le hs.1
  have hsb : Icc 0 t ⊆ Ioi b := fun s hs => hb.trans_le hs.1
  exact finite_comparison hK ht he (fun s hs => hy s (hsa hs)) (fun s hs => hz s (hsb hs))
    (fun s hs => hyfree s (hsa hs)) (fun s hs => hzfree s (hsb hs)) hy₀ hz₀ t ⟨ht, le_rfl⟩

theorem first_vector_limit {y : ℝ → Configuration} {a K : ℝ} {e : Plane}
    (ha : a < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) :
    Tendsto (fun t => d₁ (y t)) atTop (𝓝 (NeighborScattering.vectorLimit₁ y)) ∧
      1 / 2 ≤ ‖NeighborScattering.vectorLimit₁ y‖ ∧ ‖NeighborScattering.vectorLimit₁ y‖ ≤ 2 := by
  have hp := provisional_on_Ici ha (by linarith : 128 ≤ K) he hy hfree hy₀
  have hlimits := NeighborScattering.pair_limits_of_provisional ha (by linarith : 16 ≤ K) he hy hfree hp
  have hlim := hlimits.2.2.1
  refine ⟨hlim, ?_, ?_⟩
  · apply ge_of_tendsto hlim.norm
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (hp t ht).1.1.le
  · apply le_of_tendsto hlim.norm
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (hp t ht).1.2.le

/-- Actual limiting pair vectors are uniformly Lipschitz in the initial
pair data; no limiting stability hypothesis is used. -/
theorem first_limit_comparison {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ‖NeighborScattering.vectorLimit₁ y - NeighborScattering.vectorLimit₁ z‖ ≤
      2 * vectorDistance (y 0) (z 0) + relativeMidpointDistance (y 0) (z 0) / K := by
  have hlimy := (first_vector_limit ha hK he hy hyfree hy₀).1
  have hlimz := (first_vector_limit hb hK he hz hzfree hz₀).1
  have hcompare := global_comparison ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  apply le_of_tendsto (hlimy.sub hlimz).norm
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  exact (le_add_of_nonneg_right (norm_nonneg (d₂ (y t) - d₂ (z t)))).trans (hcompare t ht).1

def normalized (v : Plane) : Plane := v / (‖v‖ : ℂ)

theorem normalized_norm {v : Plane} (hv : v ≠ 0) : ‖normalized v‖ = 1 := by
  rw [normalized, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
  exact div_self (ne_of_gt (norm_pos_iff.mpr hv))

theorem normalized_comparison {v w : Plane} (hv : 1 / 2 ≤ ‖v‖) (hw : 1 / 2 ≤ ‖w‖) :
    ‖normalized v - normalized w‖ ≤ 4 * ‖v - w‖ := by
  have hvpos : 0 < ‖v‖ := by linarith
  have hwpos : 0 < ‖w‖ := by linarith
  have hv₀ : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hvpos)
  have hw₀ : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwpos)
  have heq : normalized v - normalized w =
      (v - w) / (‖v‖ : ℂ) + w * ((‖w‖ - ‖v‖ : ℝ) : ℂ) / ((‖v‖ : ℂ) * (‖w‖ : ℂ)) := by
    unfold normalized
    push_cast
    field_simp
    ring
  have hnormdiff : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le w v
  rw [heq]
  calc
    _ ≤ ‖(v - w) / (‖v‖ : ℂ)‖ +
        ‖w * ((‖w‖ - ‖v‖ : ℝ) : ℂ) / ((‖v‖ : ℂ) * (‖w‖ : ℂ))‖ := norm_add_le _ _
    _ = ‖v - w‖ / ‖v‖ + ‖w‖ * |‖w‖ - ‖v‖| / (‖v‖ * ‖w‖) := by
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg v), abs_of_nonneg (norm_nonneg w)]
    _ = (‖v - w‖ + |‖w‖ - ‖v‖|) / ‖v‖ := by field_simp
    _ ≤ (2 * ‖v - w‖) / ‖v‖ := div_le_div_of_nonneg_right (by linarith) hvpos.le
    _ ≤ 4 * ‖v - w‖ := (div_le_iff₀ hvpos).mpr (by nlinarith [norm_nonneg (v - w)])

/-- A concrete global forward orbit predicate, using only the actual field. -/
def IsForwardOrbit (x : Configuration) (y : ℝ → Configuration) : Prop :=
  y 0 = x ∧ ∃ a < 0, ∀ t ∈ Ioi a,
    y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t

/-- An actual orbit is selected wherever one has been proved to exist.
Values outside that existence domain have no asserted dynamical meaning. -/
def selectedOrbit (x : Configuration) : ℝ → Configuration := by
  classical
  exact if h : ∃ y, IsForwardOrbit x y then Classical.choose h else fun _ => x

theorem selectedOrbit_spec {x : Configuration} (hx : ∃ y, IsForwardOrbit x y) :
    IsForwardOrbit x (selectedOrbit x) := by
  classical
  rw [selectedOrbit, dif_pos hx]
  exact Classical.choose_spec hx

def exitDirection (x : Configuration) : Plane := normalized (NeighborScattering.velocity₁ (selectedOrbit x))

theorem selectedOrbit_spec_of_margins {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1) (hx : InitialMargins K e x) :
    IsForwardOrbit x (selectedOrbit x) := by
  obtain ⟨ε, hε, y, hy₀, hy, _⟩ := NeighborContinuation.exists_global_forward
    (by linarith : 128 ≤ K) he hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  exact selectedOrbit_spec ⟨y, hy₀, -ε, neg_neg_of_pos hε, hy⟩

theorem selected_velocity_norm_ge {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1) (hx : InitialMargins K e x) :
    1 / 2 ≤ ‖NeighborScattering.velocity₁ (selectedOrbit x)‖ := by
  obtain ⟨hy₀, a, ha, hy⟩ := selectedOrbit_spec_of_margins hK he hx
  have hx₀ : InitialMargins K e (selectedOrbit x 0) := by rw [hy₀]; exact hx
  have hlim := first_vector_limit ha hK he (fun t ht => (hy t ht).2) (fun t ht => (hy t ht).1) hx₀
  have hpos : 0 < ‖NeighborScattering.vectorLimit₁ (selectedOrbit x)‖ := by linarith [hlim.2.1]
  rw [NeighborScattering.velocity₁, norm_neg, norm_kernel]
  simpa only [one_div] using one_div_le_one_div_of_le hpos hlim.2.2

theorem exitDirection_norm {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1) (hx : InitialMargins K e x) : ‖exitDirection x‖ = 1 := by
  apply normalized_norm
  exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (selected_velocity_norm_ge hK he hx))

/-- The actual normalized scattering direction is Lipschitz in the initial
configuration distance. The constant is absolute on the fixed neighborhood. -/
theorem exitDirection_comparison {x w : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1) (hx : InitialMargins K e x) (hw : InitialMargins K e w) :
    ‖exitDirection x - exitDirection w‖ ≤ 144 * ‖x - w‖ := by
  have hKpos : 0 < K := by linarith
  obtain ⟨hy₀, a, ha, hy⟩ := selectedOrbit_spec_of_margins hK he hx
  obtain ⟨hz₀, b, hb, hz⟩ := selectedOrbit_spec_of_margins hK he hw
  have hxi : InitialMargins K e (selectedOrbit x 0) := by rw [hy₀]; exact hx
  have hwi : InitialMargins K e (selectedOrbit w 0) := by rw [hz₀]; exact hw
  have hDy := first_vector_limit ha hK he (fun t ht => (hy t ht).2) (fun t ht => (hy t ht).1) hxi
  have hDz := first_vector_limit hb hK he (fun t ht => (hz t ht).2) (fun t ht => (hz t ht).1) hwi
  have hcompare := first_limit_comparison ha hb hK he
    (fun t ht => (hy t ht).2) (fun t ht => (hz t ht).2)
    (fun t ht => (hy t ht).1) (fun t ht => (hz t ht).1) hxi hwi
  rw [hy₀, hz₀] at hcompare
  have hcoordinates (i : Fin 4) : ‖x i - w i‖ ≤ ‖x - w‖ := norm_le_pi_norm (x - w) i
  have hpair := ReferenceMargins.pair_difference_bounds hcoordinates
  have hD₀ : vectorDistance x w ≤ 4 * ‖x - w‖ := by unfold vectorDistance; linarith [hpair.1, hpair.2.1]
  have hQ₀ : relativeMidpointDistance x w / K ≤ ‖x - w‖ := by
    apply (div_le_iff₀ hKpos).mpr
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ K) (norm_nonneg (x - w))
    dsimp only [relativeMidpointDistance]
    nlinarith [hpair.2.2]
  have hD : ‖NeighborScattering.vectorLimit₁ (selectedOrbit x) -
      NeighborScattering.vectorLimit₁ (selectedOrbit w)‖ ≤ 9 * ‖x - w‖ := by linarith
  have hV : ‖NeighborScattering.velocity₁ (selectedOrbit x) -
      NeighborScattering.velocity₁ (selectedOrbit w)‖ ≤ 36 * ‖x - w‖ := by
    unfold NeighborScattering.velocity₁
    rw [neg_sub_neg, norm_sub_rev]
    calc
      _ ≤ ‖NeighborScattering.vectorLimit₁ (selectedOrbit x) -
          NeighborScattering.vectorLimit₁ (selectedOrbit w)‖ / (1 / 2 : ℝ) ^ 2 :=
        norm_kernel_sub_le (by norm_num) hDy.2.1 hDz.2.1
      _ ≤ (9 * ‖x - w‖) / (1 / 2 : ℝ) ^ 2 := div_le_div_of_nonneg_right hD (sq_nonneg _)
      _ = 36 * ‖x - w‖ := by ring
  exact (normalized_comparison (selected_velocity_norm_ge hK he hx)
    (selected_velocity_norm_ge hK he hw)).trans (by linarith)

/-- Selection does not change the actual forward evolution: local uniqueness
identifies it with every other genuine forward orbit of the same state. -/
theorem selectedOrbit_eq {x : Configuration} {y : ℝ → Configuration} (hy : IsForwardOrbit x y) :
    ∀ t ∈ Ici 0, selectedOrbit x t = y t := by
  obtain ⟨hy₀, a, ha, hyactual⟩ := hy
  obtain ⟨hs₀, b, hb, hsactual⟩ := selectedOrbit_spec ⟨y, hy₀, a, ha, hyactual⟩
  have hmax : max a b < 0 := max_lt ha hb
  have hEq := NeighborContinuation.solution_eqOn isOpen_Ioi isPreconnected_Ioi
    (show (0 : ℝ) ∈ Ioi (max a b) from hmax)
    (fun t ht => (hsactual t ((le_max_right a b).trans_lt ht)).2)
    (fun t ht => (hyactual t ((le_max_left a b).trans_lt ht)).2)
    (fun t ht => (hsactual t ((le_max_right a b).trans_lt ht)).1)
    (hs₀.trans hy₀.symm)
  exact fun t ht => hEq (hmax.trans_le ht)

theorem selected_velocity_limit {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1) (hx : InitialMargins K e x) :
    NeighborScattering.velocity₁ (selectedOrbit x) ≠ 0 ∧
      Tendsto (fun t => m₁ (field (selectedOrbit x t))) atTop
        (𝓝 (NeighborScattering.velocity₁ (selectedOrbit x))) := by
  obtain ⟨hy₀, a, ha, hy⟩ := selectedOrbit_spec_of_margins hK he hx
  have hx₀ : InitialMargins K e (selectedOrbit x 0) := by rw [hy₀]; exact hx
  have hp := provisional_on_Ici ha (by linarith : 128 ≤ K) he
    (fun t ht => (hy t ht).2) (fun t ht => (hy t ht).1) hx₀
  have hlimits := NeighborScattering.pair_limits_of_provisional ha (by linarith : 16 ≤ K) he
    (fun t ht => (hy t ht).2) (fun t ht => (hy t ht).1) hp
  exact ⟨hlimits.2.2.2.2.1, hlimits.2.2.2.2.2.2.1⟩

/-- For the actual central reference, both improper-integral definitions
give exactly the same limiting first-pair vector. -/
theorem selected_reference_vector {u : ℝ → VortexState} {a : ℝ} (ha : a < 0)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree) :
    NeighborScattering.vectorLimit₁ (selectedOrbit (ReferenceMargins.reference u)) =
      OutgoingAsymptotics.vectorLimit u := by
  let c : ℝ → Configuration := fun t => centralState (u t).1 (u t).2
  have hc : IsForwardOrbit (ReferenceMargins.reference u) c := by
    refine ⟨rfl, a, ha, ?_⟩
    intro t ht
    have hz : HasDerivAt (fun s => (u s).1) (positiveVelocity (u t).1 (u t).2) t := by
      simpa [isolatedField, ContinuousLinearMap.comp_apply] using (hu t ht).hasFDerivAt.fst.hasDerivAt
    have hw : HasDerivAt (fun s => (u s).2) (negativeVelocity (u t).1 (u t).2) t := by
      simpa [isolatedField, ContinuousLinearMap.comp_apply] using (hu t ht).hasFDerivAt.snd.hasDerivAt
    exact ⟨(centralState_mem_collisionFree_iff _ _).mpr (hfree t ht), hasDerivAt_centralState hz hw⟩
  have hEq := selectedOrbit_eq hc
  have hinit := (selectedOrbit_spec ⟨c, hc⟩).1
  have hintegral : (∫ t in Ioi 0, d₁ (field (selectedOrbit (ReferenceMargins.reference u) t))) =
      ∫ t in Ioi 0, OutgoingAsymptotics.vectorVelocity u t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change d₁ (field (selectedOrbit (ReferenceMargins.reference u) t)) = OutgoingAsymptotics.vectorVelocity u t
    rw [hEq t (show 0 < t from ht).le]
    simp only [c, d₁, field_central_zero, field_central_two, OutgoingAsymptotics.vectorVelocity]
  rw [NeighborScattering.vectorLimit₁, OutgoingAsymptotics.vectorLimit, hinit, hintegral]
  exact congrArg (fun v => v + ∫ t in Ioi 0, OutgoingAsymptotics.vectorVelocity u t)
    (ReferenceMargins.central_d₁ (u 0).1 (u 0).2)

theorem exitDirection_reference {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree)
    (hA₀ : Intrinsic.A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR₀ : Intrinsic.R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    exitDirection (ReferenceMargins.reference u) = OutgoingAsymptotics.outDirection u := by
  obtain ⟨_, _, _, heunit, _, _⟩ := OutgoingAsymptotics.vector_asymptotics ha hK hu hfree
    hA₀ hV₀ hU₀ hC₀ hR₀
  have hvector := selected_reference_vector ha hu hfree
  simp only [exitDirection, NeighborScattering.velocity₁, hvector,
    show -kernel (OutgoingAsymptotics.vectorLimit u) = OutgoingAsymptotics.outDirection u from rfl,
    normalized, heunit, Complex.ofReal_one, div_one]

/-- The actual fixed reference neighborhood supports the genuine normalized
exit map, with its source reference value and a uniform Lipschitz constant. -/
theorem exit_map_on_reference {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 1024 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree)
    (hA₀ : Intrinsic.A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR₀ : Intrinsic.R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    exitDirection (ReferenceMargins.reference u) = OutgoingAsymptotics.outDirection u ∧
      (∀ x : Configuration, (∀ i : Fin 4, ‖x i - ReferenceMargins.reference u i‖ < 1 / 4096) →
        IsForwardOrbit x (selectedOrbit x) ∧ NeighborScattering.velocity₁ (selectedOrbit x) ≠ 0 ∧
        Tendsto (fun t => m₁ (field (selectedOrbit x t))) atTop
          (𝓝 (NeighborScattering.velocity₁ (selectedOrbit x))) ∧ ‖exitDirection x‖ = 1) ∧
      ∀ x z : Configuration, (∀ i : Fin 4, ‖x i - ReferenceMargins.reference u i‖ < 1 / 4096) →
        (∀ i : Fin 4, ‖z i - ReferenceMargins.reference u i‖ < 1 / 4096) →
        ‖exitDirection x - exitDirection z‖ ≤ 144 * ‖x - z‖ := by
  obtain ⟨he, h₁, h₂, hpar, htrans⟩ := ReferenceMargins.reference_margins ha hK hu hfree
    hA₀ hV₀ hU₀ hC₀ hR₀
  have hmargins (x : Configuration) (hx : ∀ i : Fin 4,
      ‖x i - ReferenceMargins.reference u i‖ < 1 / 4096) : InitialMargins K
      (OutgoingAsymptotics.outDirection u) x :=
    ReferenceMargins.nearby_initial_margins hK he h₁ h₂ hpar htrans hx
  refine ⟨exitDirection_reference ha (by linarith) hu hfree hA₀ hV₀ hU₀ hC₀ hR₀, ?_, ?_⟩
  · intro x hx
    have hm := hmargins x hx
    have hv := selected_velocity_limit hK he hm
    exact ⟨selectedOrbit_spec_of_margins hK he hm, hv.1, hv.2, exitDirection_norm hK he hm⟩
  · intro x z hx hz
    exact exitDirection_comparison hK he (hmargins x hx) (hmargins z hz)

/-- The source exit-map clause for the exact original h,θ orbit and its
true fixed-section crossing. Every nearby-state evolution, its nonzero
limiting velocity, the reference value and the Lipschitz bound are proved
from those source parameters alone. -/
theorem exists_source_exit_map (h θ K : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16)
    (hK : 1024 ≤ K) :
    ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, u t ∈ EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      ∃ T > 0, Intrinsic.R (u T).1 (u T).2 = 8 * K ^ 2 ∧
      (let v : ℝ → VortexState := fun s => u (T + s)
       exitDirection (ReferenceMargins.reference v) = OutgoingAsymptotics.outDirection v ∧
       (∀ x : Configuration, (∀ i : Fin 4, ‖x i - ReferenceMargins.reference v i‖ < 1 / 4096) →
         IsForwardOrbit x (selectedOrbit x) ∧ NeighborScattering.velocity₁ (selectedOrbit x) ≠ 0 ∧
         Tendsto (fun t => m₁ (field (selectedOrbit x t))) atTop
           (𝓝 (NeighborScattering.velocity₁ (selectedOrbit x))) ∧ ‖exitDirection x‖ = 1) ∧
       ∀ x z : Configuration, (∀ i : Fin 4, ‖x i - ReferenceMargins.reference v i‖ < 1 / 4096) →
         (∀ i : Fin 4, ‖z i - ReferenceMargins.reference v i‖ < 1 / 4096) →
         ‖exitDirection x - exitDirection z‖ ≤ 144 * ‖x - z‖) := by
  obtain ⟨ε, hε, u, hu₀, hu, _, _, _, _, hsections⟩ :=
    GlobalOutgoing.exists_source_orbit h θ hh hhsmall
  have hsnonneg := Real.sqrt_nonneg (h ^ 2 + 16)
  have hsq := Real.sq_sqrt (show 0 ≤ h ^ 2 + 16 by positivity)
  have hsbound : Real.sqrt (h ^ 2 + 16) < 5 := by nlinarith
  have hsum : h + Real.sqrt (h ^ 2 + 16) < 8 := by linarith
  have hsum2 : (h + Real.sqrt (h ^ 2 + 16)) ^ 2 < 64 := by
    nlinarith only [(sq_lt_sq₀ (show 0 ≤ h + Real.sqrt (h ^ 2 + 16) by positivity)
      (show (0 : ℝ) ≤ 8 by norm_num)).mpr hsum]
  have hRh : Outgoing.initialRadius h < 4 := by unfold Outgoing.initialRadius; nlinarith
  have hrout : Outgoing.initialRadius h < 8 * K ^ 2 := by nlinarith
  obtain ⟨T, hT, hRT, _, _, _⟩ := hsections (8 * K ^ 2) hrout
  let a : ℝ := -ε - T
  let v : ℝ → VortexState := fun s => u (T + s)
  have ha : a < 0 := by dsimp only [a]; linarith
  have hshift (s : ℝ) (hs : s ∈ Ioi a) : T + s ∈ Ioi (-ε) := by
    change a < s at hs
    dsimp only [a] at hs
    change -ε < T + s
    linarith
  have hv (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt v (isolatedField (v s)) s := by
    have hd := (hu (T + s) (hshift s hs)).2.1.scomp s ((hasDerivAt_id s).const_add T)
    simpa only [v, Function.comp_def, id_eq, one_smul] using hd
  have hvfree (s : ℝ) (hs : s ∈ Ioi a) : v s ∈ EulerLean.Vortex.collisionFree :=
    (hu (T + s) (hshift s hs)).1
  have hTT : T ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans hT
  obtain ⟨_, _, hAt, hVt, hUt, _, hCt, _⟩ := hu T hTT
  have hAv : Intrinsic.A (v 0).1 (v 0).2 = 1 := by simpa only [v, add_zero] using hAt
  have hVv : ActualSaddle.V (v 0).1 (v 0).2 = 0 := by simpa only [v, add_zero] using hVt
  have hUv : 0 < ActualSaddle.U (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hUt
  have hCv : 0 < Intrinsic.C (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hCt
  have hRv : Intrinsic.R (v 0).1 (v 0).2 = 8 * K ^ 2 := by simpa only [v, add_zero] using hRT
  refine ⟨u, hu₀, ?_, T, hT, hRT, ?_⟩
  · intro t ht
    have htu : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
    exact ⟨(hu t htu).1, (hu t htu).2.1⟩
  · exact exit_map_on_reference ha hK hv hvfree hAv hVv hUv hCv hRv

end EulerLean.Vortex.ExitMap
