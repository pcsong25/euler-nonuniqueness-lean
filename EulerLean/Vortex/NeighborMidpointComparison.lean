import EulerLean.Vortex.ExitMap

/-!
# Individual midpoint comparison for the actual outgoing neighbors

Source: the proof of Proposition 2.2, PDF p.16, the isolated midpoint
comparison reused in (5.6). The full four-vortex equations and initial
margins give uniform velocity comparison, then actual finite-interval FTC
gives the individual midpoint and position comparisons at every future time.
No future closeness or conservation of the unweighted centroid is assumed.
-/

noncomputable section

namespace EulerLean.Vortex.NeighborMidpointComparison

open Set Filter MeasureTheory ConfigurationField GeneralPairs NeighborComparison

theorem midpoint_initial_differences (x z : Configuration) :
    ‖m₁ x - m₁ z‖ ≤ ‖x - z‖ ∧ ‖m₂ x - m₂ z‖ ≤ ‖x - z‖ := by
  have hcoord (i : Fin 4) : ‖x i - z i‖ ≤ ‖x - z‖ := norm_le_pi_norm (x - z) i
  have h₁ : m₁ x - m₁ z = ((x 0 - z 0) + (x 2 - z 2)) / 2 := by unfold m₁; ring
  have h₂ : m₂ x - m₂ z = ((x 1 - z 1) + (x 3 - z 3)) / 2 := by unfold m₂; ring
  constructor
  · rw [h₁, norm_div]
    norm_num
    linarith [norm_add_le (x 0 - z 0) (x 2 - z 2), hcoord 0, hcoord 2]
  · rw [h₂, norm_div]
    norm_num
    linarith [norm_add_le (x 1 - z 1) (x 3 - z 3), hcoord 1, hcoord 3]

theorem initial_pair_distances {K : ℝ} (hK : 1024 ≤ K) (x z : Configuration) :
    vectorDistance x z ≤ 4 * ‖x - z‖ ∧ relativeMidpointDistance x z / K ≤ ‖x - z‖ := by
  have hp := ReferenceMargins.pair_difference_bounds
    (fun i : Fin 4 => norm_le_pi_norm (x - z) i)
  constructor
  · unfold vectorDistance
    linarith [hp.1, hp.2.1]
  · apply (div_le_iff₀ (show 0 < K by linarith)).mpr
    have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K by linarith) (norm_nonneg (x - z))
    dsimp only [relativeMidpointDistance]
    nlinarith [hp.2.2]

/-- Both individual midpoint rows retain the actual first-difference
correction, without replacing their sum by a conserved centroid. -/
theorem provisional_midpoint_velocity_comparison {K t : ℝ} {e : Plane} {y z : Configuration}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1)
    (hy : NeighborBootstrap.Provisional K e t y) (hz : NeighborBootstrap.Provisional K e t z) :
    ‖m₁ (field y) - m₁ (field z)‖ ≤
        4 * vectorDistance y z + 20 * vectorDistance y z / (K + t) ^ 2 +
          64 * relativeMidpointDistance y z / (K + t) ^ 3 ∧
      ‖m₂ (field y) - m₂ (field z)‖ ≤
        4 * vectorDistance y z + 20 * vectorDistance y z / (K + t) ^ 2 +
          64 * relativeMidpointDistance y z / (K + t) ^ 3 := by
  have hr : 1 ≤ (K + t) / 2 := by linarith
  have hs := provisional_separations hK ht he hy
  have hs' := provisional_separations hK ht he hz
  have hc₁ := midpointCorrection_comparison hr hz.1.2.le hz.2.1.2.le hs.1 hs'.1
  have hc₂ := midpointCorrection_comparison hr hz.2.1.2.le hz.1.2.le hs.2 hs'.2
  have hneg : -q y - -q z = -(q y - q z) := by abel
  rw [hneg, norm_neg] at hc₂
  have hc₁' : ‖midpointCorrection (q y) (d₁ y) (d₂ y) -
      midpointCorrection (q z) (d₁ z) (d₂ z)‖ ≤
      20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3 := by
    apply hc₁.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring
  have hc₂' : ‖midpointCorrection (-q y) (d₂ y) (d₁ y) -
      midpointCorrection (-q z) (d₂ z) (d₁ z)‖ ≤
      20 * vectorDistance y z / (K + t) ^ 2 + 64 * relativeMidpointDistance y z / (K + t) ^ 3 := by
    apply hc₂.trans_eq
    unfold vectorDistance relativeMidpointDistance
    field_simp
    ring
  have hk₁ : ‖kernel (d₁ y) - kernel (d₁ z)‖ ≤ 4 * vectorDistance y z := by
    apply (norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hy.1.1.le hz.1.1.le).trans
    unfold vectorDistance
    norm_num
    linarith [norm_nonneg (d₂ y - d₂ z)]
  have hk₂ : ‖kernel (d₂ y) - kernel (d₂ z)‖ ≤ 4 * vectorDistance y z := by
    apply (norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hy.2.1.1.le hz.2.1.1.le).trans
    unfold vectorDistance
    norm_num
    linarith [norm_nonneg (d₁ y - d₁ z)]
  constructor
  · rw [m₁_field, m₁_field]
    have hdiff : -kernel (d₁ y) + midpointCorrection (q y) (d₁ y) (d₂ y) -
        (-kernel (d₁ z) + midpointCorrection (q z) (d₁ z) (d₂ z)) =
        -(kernel (d₁ y) - kernel (d₁ z)) +
          (midpointCorrection (q y) (d₁ y) (d₂ y) - midpointCorrection (q z) (d₁ z) (d₂ z)) := by abel
    rw [hdiff]
    exact (norm_add_le _ _).trans ((add_le_add (by simpa only [norm_neg] using hk₁) hc₁').trans_eq (by ring))
  · rw [m₂_field, m₂_field]
    have hdiff : -kernel (d₂ y) + midpointCorrection (-q y) (d₂ y) (d₁ y) -
        (-kernel (d₂ z) + midpointCorrection (-q z) (d₂ z) (d₁ z)) =
        -(kernel (d₂ y) - kernel (d₂ z)) +
          (midpointCorrection (-q y) (d₂ y) (d₁ y) - midpointCorrection (-q z) (d₂ z) (d₁ z)) := by abel
    rw [hdiff]
    exact (norm_add_le _ _).trans ((add_le_add (by simpa only [norm_neg] using hk₂) hc₂').trans_eq (by ring))

theorem global_pair_distance_bounds {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Ici 0, vectorDistance (y t) (z t) ≤ 9 * ‖y 0 - z 0‖ ∧
      relativeMidpointDistance (y t) (z t) / (K + t) ≤ 92 * ‖y 0 - z 0‖ := by
  have hc := ExitMap.global_comparison ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  have hinit := initial_pair_distances hK (y 0) (z 0)
  intro t ht
  have h := hc t ht
  constructor <;> linarith [h.1, h.2, hinit.1, hinit.2]

/-- Actual global ODEs and initial margins yield a uniform difference of
each midpoint velocity. Future provisional membership is derived. -/
theorem global_midpoint_velocity_comparison {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Ici 0,
      ‖m₁ (field (y t)) - m₁ (field (z t))‖ ≤ 40 * ‖y 0 - z 0‖ ∧
      ‖m₂ (field (y t)) - m₂ (field (z t))‖ ≤ 40 * ‖y 0 - z 0‖ := by
  have hd := global_pair_distance_bounds ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  have hyp := ExitMap.provisional_on_Ici ha (by linarith : 128 ≤ K) he hy hyfree hy₀
  have hzp := ExitMap.provisional_on_Ici hb (by linarith : 128 ≤ K) he hz hzfree hz₀
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hH : 0 < K + t := by linarith
  have hbig : 6068 ≤ (K + t) ^ 2 := by
    have hlower : 1024 ≤ K + t := by linarith
    exact (by norm_num : (6068 : ℝ) ≤ 1024 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hlower 2)
  have hD := (hd t ht).1
  have hQ : relativeMidpointDistance (y t) (z t) ≤ (K + t) * (92 * ‖y 0 - z 0‖) := by
    have h := (div_le_iff₀ hH).mp (hd t ht).2
    simpa only [mul_comm] using h
  have hcorrection : 20 * vectorDistance (y t) (z t) / (K + t) ^ 2 +
      64 * relativeMidpointDistance (y t) (z t) / (K + t) ^ 3 ≤ ‖y 0 - z 0‖ := by
    calc
      _ ≤ 20 * (9 * ‖y 0 - z 0‖) / (K + t) ^ 2 +
          64 * ((K + t) * (92 * ‖y 0 - z 0‖)) / (K + t) ^ 3 := by gcongr
      _ = 6068 * ‖y 0 - z 0‖ / (K + t) ^ 2 := by field_simp; ring
      _ ≤ ‖y 0 - z 0‖ := (div_le_iff₀ (sq_pos_of_pos hH)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right hbig (norm_nonneg (y 0 - z 0))])
  have hm := provisional_midpoint_velocity_comparison (by linarith : 16 ≤ K) ht he
    (hyp t ht) (hzp t ht)
  constructor <;> linarith [hm.1, hm.2, hcorrection, hD, norm_nonneg (y 0 - z 0)]

theorem midpoint_rates_continuousOn {s : Set ℝ} {y : ℝ → Configuration}
    (hy : ∀ t ∈ s, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ s, y t ∈ ConfigurationField.collisionFree) :
    ContinuousOn (fun t => m₁ (field (y t))) s ∧ ContinuousOn (fun t => m₂ (field (y t))) s := by
  have hF (t : ℝ) (ht : t ∈ s) : ContinuousAt (fun v => field (y v)) t :=
    (field_contDiffAt (hfree t ht)).continuousAt.comp (hy t ht).continuousAt
  have hr (t : ℝ) (ht : t ∈ s) (i : Fin 4) : ContinuousAt (fun v => field (y v) i) t :=
    (continuous_apply i).continuousAt.comp (hF t ht)
  exact ⟨fun t ht => (((hr t ht 0).add (hr t ht 2)).div_const (2 : ℂ)).continuousWithinAt,
    fun t ht => (((hr t ht 1).add (hr t ht 3)).div_const (2 : ℂ)).continuousWithinAt⟩

/-- The source's individual-midpoint estimate at every nonnegative time,
from actual FTC and initial data alone. The same absolute constant works
for both pairs and every finite endpoint. -/
theorem global_midpoint_comparison {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Ici 0,
      ‖m₁ (y t) - m₁ (z t)‖ ≤ 40 * ‖y 0 - z 0‖ * (1 + t) ∧
      ‖m₂ (y t) - m₂ (z t)‖ ≤ 40 * ‖y 0 - z 0‖ * (1 + t) := by
  have hKpos : 0 < K := by linarith
  have hv := global_midpoint_velocity_comparison ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  have hinit := midpoint_initial_differences (y 0) (z 0)
  intro t ht
  have hsa : Icc 0 t ⊆ Ioi a := fun s hs => ha.trans_le hs.1
  have hsb : Icc 0 t ⊆ Ioi b := fun s hs => hb.trans_le hs.1
  have hyc := midpoint_rates_continuousOn (fun s hs => hy s (hsa hs)) (fun s hs => hyfree s (hsa hs))
  have hzc := midpoint_rates_continuousOn (fun s hs => hz s (hsb hs)) (fun s hs => hzfree s (hsb hs))
  have hd₁ (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun v => m₁ (y v) - m₁ (z v)) (m₁ (field (y s)) - m₁ (field (z s))) s := by
    have hdy : HasDerivAt (fun v => m₁ (y v)) (m₁ (field (y s))) s := by
      simpa only [m₁_field] using GeneralPairs.hasDerivAt_m₁ (hy s (hsa hs))
    have hdz : HasDerivAt (fun v => m₁ (z v)) (m₁ (field (z s))) s := by
      simpa only [m₁_field] using GeneralPairs.hasDerivAt_m₁ (hz s (hsb hs))
    exact hdy.sub hdz
  have hd₂ (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun v => m₂ (y v) - m₂ (z v)) (m₂ (field (y s)) - m₂ (field (z s))) s := by
    have hdy : HasDerivAt (fun v => m₂ (y v)) (m₂ (field (y s))) s := by
      simpa only [m₂_field] using GeneralPairs.hasDerivAt_m₂ (hy s (hsa hs))
    have hdz : HasDerivAt (fun v => m₂ (z v)) (m₂ (field (z s))) s := by
      simpa only [m₂_field] using GeneralPairs.hasDerivAt_m₂ (hz s (hsb hs))
    exact hdy.sub hdz
  have hI : (∫ s in Ioi 0, 1 / (K + s) ^ 2) = 1 / K := by
    simpa only [add_zero] using OutgoingAsymptotics.integral_decay_two (K := K) (s := 0) (by simpa using hKpos)
  have h₁ := ExitMap.norm_bound_from_decay (A := 40 * ‖y 0 - z 0‖) (B := 0)
    hKpos (by norm_num) (by norm_num : 1 < (2 : ℕ)) hd₁ (hyc.1.sub hzc.1)
    (fun s hs => by simpa only [zero_div, add_zero] using (hv s hs.1).1) hI t ⟨ht, le_rfl⟩
  have h₂ := ExitMap.norm_bound_from_decay (A := 40 * ‖y 0 - z 0‖) (B := 0)
    hKpos (by norm_num) (by norm_num : 1 < (2 : ℕ)) hd₂ (hyc.2.sub hzc.2)
    (fun s hs => by simpa only [zero_div, add_zero] using (hv s hs.1).2) hI t ⟨ht, le_rfl⟩
  constructor <;> nlinarith [hinit.1, hinit.2, norm_nonneg (y 0 - z 0)]

/-- The actual labeled position rows inherit the same linear-in-time
comparison, without any restriction on the common centroid. -/
theorem global_position_comparison {y z : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : b < 0) (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hz : ∀ t ∈ Ioi b, HasDerivAt z (field (z t)) t)
    (hyfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hzfree : ∀ t ∈ Ioi b, z t ∈ ConfigurationField.collisionFree)
    (hy₀ : InitialMargins K e (y 0)) (hz₀ : InitialMargins K e (z 0)) :
    ∀ t ∈ Ici 0, ∀ i : Fin 4, ‖y t i - z t i‖ ≤ 50 * ‖y 0 - z 0‖ * (1 + t) := by
  have hm := global_midpoint_comparison ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  have hd := global_pair_distance_bounds ha hb hK he hy hz hyfree hzfree hy₀ hz₀
  intro t ht i
  have h₁ : y t 0 - z t 0 = (m₁ (y t) - m₁ (z t)) + (d₁ (y t) - d₁ (z t)) / 2 := by unfold m₁ d₁; ring
  have h₂ : y t 2 - z t 2 = (m₁ (y t) - m₁ (z t)) - (d₁ (y t) - d₁ (z t)) / 2 := by unfold m₁ d₁; ring
  have h₃ : y t 1 - z t 1 = (m₂ (y t) - m₂ (z t)) + (d₂ (y t) - d₂ (z t)) / 2 := by unfold m₂ d₂; ring
  have h₄ : y t 3 - z t 3 = (m₂ (y t) - m₂ (z t)) - (d₂ (y t) - d₂ (z t)) / 2 := by unfold m₂ d₂; ring
  have hdn₁ : ‖d₁ (y t) - d₁ (z t)‖ ≤ 9 * ‖y 0 - z 0‖ := by
    have h := (hd t ht).1
    unfold vectorDistance at h
    linarith [norm_nonneg (d₂ (y t) - d₂ (z t))]
  have hdn₂ : ‖d₂ (y t) - d₂ (z t)‖ ≤ 9 * ‖y 0 - z 0‖ := by
    have h := (hd t ht).1
    unfold vectorDistance at h
    linarith [norm_nonneg (d₁ (y t) - d₁ (z t))]
  have hnorm (d : Plane) : ‖d / (2 : ℂ)‖ = ‖d‖ / 2 := by rw [norm_div]; norm_num
  have hs₁ := norm_add_le (m₁ (y t) - m₁ (z t)) ((d₁ (y t) - d₁ (z t)) / 2)
  have hs₂ := norm_sub_le (m₁ (y t) - m₁ (z t)) ((d₁ (y t) - d₁ (z t)) / 2)
  have hs₃ := norm_add_le (m₂ (y t) - m₂ (z t)) ((d₂ (y t) - d₂ (z t)) / 2)
  have hs₄ := norm_sub_le (m₂ (y t) - m₂ (z t)) ((d₂ (y t) - d₂ (z t)) / 2)
  rw [hnorm, ← h₁] at hs₁
  rw [hnorm, ← h₂] at hs₂
  rw [hnorm, ← h₃] at hs₃
  rw [hnorm, ← h₄] at hs₄
  have ht0 : 0 ≤ t := ht
  have hprod : 0 ≤ ‖y 0 - z 0‖ * t := mul_nonneg (norm_nonneg _) ht0
  have hupper₁ : ‖m₁ (y t) - m₁ (z t)‖ + ‖d₁ (y t) - d₁ (z t)‖ / 2 ≤
      50 * ‖y 0 - z 0‖ * (1 + t) := by
    apply (add_le_add (hm t ht).1 (div_le_div_of_nonneg_right hdn₁ (by norm_num))).trans
    nlinarith [norm_nonneg (y 0 - z 0)]
  have hupper₂ : ‖m₂ (y t) - m₂ (z t)‖ + ‖d₂ (y t) - d₂ (z t)‖ / 2 ≤
      50 * ‖y 0 - z 0‖ * (1 + t) := by
    apply (add_le_add (hm t ht).2 (div_le_div_of_nonneg_right hdn₂ (by norm_num))).trans
    nlinarith [norm_nonneg (y 0 - z 0)]
  fin_cases i
  · exact hs₁.trans hupper₁
  · exact hs₃.trans hupper₂
  · exact hs₂.trans hupper₁
  · exact hs₄.trans hupper₂

end EulerLean.Vortex.NeighborMidpointComparison
