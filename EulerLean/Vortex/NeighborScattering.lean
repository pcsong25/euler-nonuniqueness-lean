import EulerLean.Vortex.ReferenceMargins

/-!
# Nonzero limiting velocities for nearby outgoing configurations

Source: Proposition 2.2, PDF p.16. The pair vectors and velocities are those
of the full four-vortex field. Their limits are defined by convergent actual
derivative integrals. Neither unit speed nor opposite limiting vectors is
imposed on the nearby trajectories. Two-orbit Lipschitz comparison remains
separate from these convergence statements.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Vortex.NeighborScattering

open ConfigurationField GeneralPairs NeighborBootstrap

def vectorLimit₁ (y : ℝ → Configuration) : Plane := d₁ (y 0) + ∫ t in Ioi 0, d₁ (field (y t))
def vectorLimit₂ (y : ℝ → Configuration) : Plane := d₂ (y 0) + ∫ t in Ioi 0, d₂ (field (y t))
def velocity₁ (y : ℝ → Configuration) : Plane := -kernel (vectorLimit₁ y)
def velocity₂ (y : ℝ → Configuration) : Plane := -kernel (vectorLimit₂ y)

/-- The common analytic tail argument for the two actual general pair vectors. -/
theorem cubic_limit {d v : ℝ → Plane} {K : ℝ} (hK : 0 < K)
    (hd : ∀ t ∈ Ici 0, HasDerivAt d (v t) t) (hv : ContinuousOn v (Ici 0))
    (hbound : ∀ t ∈ Ici 0, ‖v t‖ ≤ 128 / (K + t) ^ 3)
    (hlen : ∀ t ∈ Ici 0, 1 / 2 ≤ ‖d t‖ ∧ ‖d t‖ ≤ 2) :
    IntegrableOn v (Ioi 0) ∧
      Tendsto d atTop (𝓝 (d 0 + ∫ t in Ioi 0, v t)) ∧
      (1 / 2 ≤ ‖d 0 + ∫ t in Ioi 0, v t‖ ∧ ‖d 0 + ∫ t in Ioi 0, v t‖ ≤ 2) ∧
      ∀ s ∈ Ici 0, ‖d s - (d 0 + ∫ t in Ioi 0, v t)‖ ≤ 64 / (K + s) ^ 2 := by
  have hint := OutgoingAsymptotics.integrable_of_decay hK (by norm_num : 1 < (3 : ℕ)) hv hbound
  have hLT := OutgoingAsymptotics.tendsto_integral_limit_and_tail hd hint
  have hlo : 1 / 2 ≤ ‖d 0 + ∫ t in Ioi 0, v t‖ := by
    apply ge_of_tendsto hLT.1.norm
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (hlen t ht).1
  have hhi : ‖d 0 + ∫ t in Ioi 0, v t‖ ≤ 2 := by
    apply le_of_tendsto hLT.1.norm
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (hlen t ht).2
  refine ⟨hint, hLT.1, ⟨hlo, hhi⟩, ?_⟩
  intro s hs
  have hKs : 0 < K + s := hK.trans_le (le_add_of_nonneg_right hs)
  have hmajor : IntegrableOn (fun t : ℝ => 128 / (K + t) ^ 3) (Ioi s) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (OutgoingAsymptotics.integrable_decay (K := K) (s := s) (n := 3) hKs (by norm_num)).const_mul 128
  calc
    ‖d s - (d 0 + ∫ t in Ioi 0, v t)‖ = ‖∫ t in Ioi s, v t‖ := by
      rw [norm_sub_rev, hLT.2 s hs]
    _ ≤ ∫ t in Ioi s, 128 / (K + t) ^ 3 := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t (hs.trans (show s < t from ht).le)
    _ = 64 / (K + s) ^ 2 := by
      have heq : (fun t : ℝ => 128 / (K + t) ^ 3) =
          (fun t => 128 * (1 / (K + t) ^ 3)) := by funext t; ring
      rw [heq, integral_const_mul, OutgoingAsymptotics.integral_decay_three hKs]
      field_simp
      ring

/-- A pair vector with the proved tail and uniform positive length gives a
genuine nonzero limiting midpoint velocity. -/
theorem midpoint_velocity_limit {d v : ℝ → Plane} {D : Plane} {K : ℝ}
    (hlen : ∀ t ∈ Ici 0, 1 / 2 ≤ ‖d t‖) (hD : 1 / 2 ≤ ‖D‖)
    (htail : ∀ t ∈ Ici 0, ‖d t - D‖ ≤ 64 / (K + t) ^ 2)
    (hcorr : ∀ t ∈ Ici 0, ‖v t + kernel (d t)‖ ≤ 16 / (K + t) ^ 2) :
    -kernel D ≠ 0 ∧ Tendsto v atTop (𝓝 (-kernel D)) ∧
      ∀ t ∈ Ici 0, ‖v t - -kernel D‖ ≤ 272 / (K + t) ^ 2 := by
  have hnonzero : -kernel D ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_neg, norm_kernel]
    exact inv_pos.mpr (by linarith)
  have hbound (t : ℝ) (ht : t ∈ Ici 0) : ‖v t - -kernel D‖ ≤ 272 / (K + t) ^ 2 := by
    have hk := norm_kernel_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hD (hlen t ht)
    have hdiff : ‖kernel D - kernel (d t)‖ ≤ 256 / (K + t) ^ 2 := by
      rw [norm_sub_rev D (d t)] at hk
      calc
        _ ≤ ‖d t - D‖ / (1 / 2 : ℝ) ^ 2 := hk
        _ ≤ (64 / (K + t) ^ 2) / (1 / 2 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (htail t ht) (sq_nonneg _)
        _ = 256 / (K + t) ^ 2 := by ring
    have heq : v t - -kernel D = (v t + kernel (d t)) + (kernel D - kernel (d t)) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (hcorr t ht) hdiff).trans_eq (by ring))
  have hzero : Tendsto (fun t => ‖v t - -kernel D‖) atTop (𝓝 0) := by
    have hdec := (OutgoingAsymptotics.decay_tendsto_zero K (by norm_num : 0 < (2 : ℕ))).const_mul 272
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hdec)
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simpa only [mul_one_div] using hbound t ht
  refine ⟨hnonzero, ?_, hbound⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero

/-- The general pair equations give both actual midpoint corrections as well
as the cubic vector rates throughout the proved provisional region. -/
theorem field_bounds {y : Configuration} {K t : ℝ} {e : Plane}
    (hK : 16 ≤ K) (ht : 0 ≤ t) (he : ‖e‖ = 1) (hp : Provisional K e t y) :
    ‖d₁ (field y)‖ ≤ 128 / (K + t) ^ 3 ∧ ‖d₂ (field y)‖ ≤ 128 / (K + t) ^ 3 ∧
      ‖m₁ (field y) + kernel (d₁ y)‖ ≤ 16 / (K + t) ^ 2 ∧
        ‖m₂ (field y) + kernel (d₂ y)‖ ≤ 16 / (K + t) ^ 2 := by
  have hH : 4 ≤ K + t := by linarith
  have hinner : inner ℝ (q y) e ≤ ‖q y‖ := by
    simpa only [he, mul_one] using real_inner_le_norm (q y) e
  have hQ : K + t ≤ ‖q y‖ := hp.2.2.1.le.trans hinner
  have hQneg : K + t ≤ ‖-q y‖ := by simpa only [norm_neg] using hQ
  have hfirst := pair_rate_bounds hH hQ hp.1.2.le hp.2.1.2.le
  have hsecond := pair_rate_bounds hH hQneg hp.2.1.2.le hp.1.2.le
  have hd := provisional_field_bounds hK ht he hp.weaken
  have hm₁eq : m₁ (field y) + kernel (d₁ y) = midpointCorrection (q y) (d₁ y) (d₂ y) := by
    rw [m₁_field]
    abel
  have hm₂eq : m₂ (field y) + kernel (d₂ y) = midpointCorrection (-q y) (d₂ y) (d₁ y) := by
    rw [m₂_field]
    abel
  exact ⟨hd.1, hd.2.1, by rw [hm₁eq]; exact hfirst.2, by rw [hm₂eq]; exact hsecond.2⟩

/-- This analytic helper assumes the provisional region only as an already
proved a priori property. The source-facing existence corollary below
obtains it from `ReferenceMargins`, rather than adding it as an input. -/
theorem pair_limits_of_provisional {y : ℝ → Configuration} {a K : ℝ} {e : Plane}
    (ha : a < 0) (hK : 16 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioi a, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Ioi a, y t ∈ ConfigurationField.collisionFree)
    (hp : ∀ t ∈ Ici 0, Provisional K e t (y t)) :
    IntegrableOn (fun t => d₁ (field (y t))) (Ioi 0) ∧
      IntegrableOn (fun t => d₂ (field (y t))) (Ioi 0) ∧
      Tendsto (fun t => d₁ (y t)) atTop (𝓝 (vectorLimit₁ y)) ∧
      Tendsto (fun t => d₂ (y t)) atTop (𝓝 (vectorLimit₂ y)) ∧
      velocity₁ y ≠ 0 ∧ velocity₂ y ≠ 0 ∧
      Tendsto (fun t => m₁ (field (y t))) atTop (𝓝 (velocity₁ y)) ∧
      Tendsto (fun t => m₂ (field (y t))) atTop (𝓝 (velocity₂ y)) ∧
      ∀ t ∈ Ici 0, ‖d₁ (y t) - vectorLimit₁ y‖ ≤ 64 / (K + t) ^ 2 ∧
        ‖d₂ (y t) - vectorLimit₂ y‖ ≤ 64 / (K + t) ^ 2 ∧
        ‖m₁ (field (y t)) - velocity₁ y‖ ≤ 272 / (K + t) ^ 2 ∧
        ‖m₂ (field (y t)) - velocity₂ y‖ ≤ 272 / (K + t) ^ 2 := by
  have hKpos : 0 < K := by linarith
  have htime (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Ioi a := ha.trans_le ht
  have hb (t : ℝ) (ht : t ∈ Ici 0) := field_bounds hK ht he (hp t ht)
  have hF (t : ℝ) (ht : t ∈ Ici 0) : ContinuousAt (fun s => field (y s)) t :=
    (field_contDiffAt (hfree t (htime t ht))).continuousAt.comp (hy t (htime t ht)).continuousAt
  have hrow (t : ℝ) (ht : t ∈ Ici 0) (i : Fin 4) :
      ContinuousAt (fun s => field (y s) i) t := (continuous_apply i).continuousAt.comp (hF t ht)
  have hc₁ : ContinuousOn (fun t => d₁ (field (y t))) (Ici 0) :=
    fun t ht => ((hrow t ht 0).sub (hrow t ht 2)).continuousWithinAt
  have hc₂ : ContinuousOn (fun t => d₂ (field (y t))) (Ici 0) :=
    fun t ht => ((hrow t ht 1).sub (hrow t ht 3)).continuousWithinAt
  have hd₁ (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun s => d₁ (y s)) (d₁ (field (y t))) t := by
    simpa only [d₁_field] using GeneralPairs.hasDerivAt_d₁ (hy t (htime t ht))
  have hd₂ (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun s => d₂ (y s)) (d₂ (field (y t))) t := by
    simpa only [d₂_field] using GeneralPairs.hasDerivAt_d₂ (hy t (htime t ht))
  obtain ⟨hi₁, hlim₁, hlen₁, htail₁⟩ := cubic_limit hKpos hd₁ hc₁ (fun t ht => (hb t ht).1)
    (fun t ht => ⟨(hp t ht).1.1.le, (hp t ht).1.2.le⟩)
  obtain ⟨hi₂, hlim₂, hlen₂, htail₂⟩ := cubic_limit hKpos hd₂ hc₂ (fun t ht => (hb t ht).2.1)
    (fun t ht => ⟨(hp t ht).2.1.1.le, (hp t ht).2.1.2.le⟩)
  obtain ⟨hv₁, hvlim₁, hvtail₁⟩ := midpoint_velocity_limit
    (fun t ht => (hp t ht).1.1.le) hlen₁.1 htail₁ (fun t ht => (hb t ht).2.2.1)
  obtain ⟨hv₂, hvlim₂, hvtail₂⟩ := midpoint_velocity_limit
    (fun t ht => (hp t ht).2.1.1.le) hlen₂.1 htail₂ (fun t ht => (hb t ht).2.2.2)
  exact ⟨hi₁, hi₂, hlim₁, hlim₂, hv₁, hv₂, hvlim₁, hvlim₂,
    fun t ht => ⟨htail₁ t ht, htail₂ t ht, hvtail₁ t ht, hvtail₂ t ht⟩⟩

/-- Every initial state in the actual source reference neighborhood has an
actual global isolated evolution and two nonzero limiting pair velocities.
All provisional hypotheses in the analytic helper have been discharged by
the constructed-neighborhood theorem. The Lipschitz exit map remains separate. -/
theorem exists_source_neighborhood_velocities (h θ K : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16)
    (hK : 1024 ≤ K) :
    ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, u t ∈ EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      ∃ T > 0, Intrinsic.R (u T).1 (u T).2 = 8 * K ^ 2 ∧
      (let v : ℝ → VortexState := fun s => u (T + s)
       ‖OutgoingAsymptotics.outDirection v‖ = 1 ∧
       ∀ x : Configuration, (∀ i : Fin 4, ‖x i - ReferenceMargins.reference v i‖ < 1 / 4096) →
         ∃ ε > 0, ∃ y : ℝ → Configuration, y 0 = x ∧
           (∀ t ∈ Ioi (-ε), y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t) ∧
           (∀ t ∈ Ici 0, Provisional K (OutgoingAsymptotics.outDirection v) t (y t) ∧
             ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y t i - y t j‖) ∧
           velocity₁ y ≠ 0 ∧ velocity₂ y ≠ 0 ∧
           Tendsto (fun t => m₁ (field (y t))) atTop (𝓝 (velocity₁ y)) ∧
           Tendsto (fun t => m₂ (field (y t))) atTop (𝓝 (velocity₂ y))) := by
  obtain ⟨u, hu₀, hu, T, hT, hRT, he, hneighbors⟩ :=
    ReferenceMargins.exists_source_neighborhood h θ K hh hhsmall hK
  refine ⟨u, hu₀, hu, T, hT, hRT, he, ?_⟩
  intro x hnear
  obtain ⟨ε, hε, y, hy₀, hy, hp⟩ := hneighbors x hnear
  obtain ⟨_, _, _, _, hv₁, hv₂, hlim₁, hlim₂, _⟩ :=
    pair_limits_of_provisional (neg_neg_of_pos hε) (by linarith : 16 ≤ K) he
      (fun t ht => (hy t ht).2) (fun t ht => (hy t ht).1) (fun t ht => (hp t ht).1)
  exact ⟨ε, hε, y, hy₀, hy, hp, hv₁, hv₂, hlim₁, hlim₂⟩

end EulerLean.Vortex.NeighborScattering
