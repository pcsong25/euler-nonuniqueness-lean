import EulerLean.Vortex.NeighborBootstrap

/-!
# Continuation of general outgoing configurations from initial margins

Source: the no-failure and continuation step of Proposition 2.2, PDF p.15.
The singular full field is used only on its proved noncollision domain.
Global smoothness is never assumed. The initial reference-neighborhood
preparation and the two-orbit scattering comparison remain separate.
-/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace EulerLean.Vortex.NeighborContinuation

open ConfigurationField GeneralPairs NeighborBootstrap

/-- Uniform interaction separation bounds the genuine full-field velocity. -/
theorem field_norm_le {y : Configuration} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ i j : Fin 4, i ≠ j → η ≤ ‖y i - y j‖) : ‖field y‖ ≤ 3 / η := by
  have hstrength (j : Fin 4) : ‖strength j‖ = 1 := by fin_cases j <;> norm_num [strength]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / η)).mpr
  intro i
  rw [field_eq_sum_erase]
  calc
    ‖∑ j ∈ Finset.univ.erase i, strength j • kernel (y i - y j)‖ ≤
        ∑ j ∈ Finset.univ.erase i, ‖strength j • kernel (y i - y j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) / η := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, hstrength, one_mul, norm_kernel]
      simpa only [one_div] using one_div_le_one_div_of_le hη
        (hsep i j (Ne.symm (Finset.mem_erase.mp hj).1))
    _ = 3 / η := by simp [Finset.card_erase_of_mem]; ring

/-- Only local regularity at the proved collision-free limiting state is
needed to extend the actual full field past a finite endpoint. -/
theorem exists_right_extension_of_tendsto {y : ℝ → Configuration} {a b : ℝ} {x : Configuration}
    (hab : a < b) (hy : ∀ t ∈ Ioo a b, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Ioo a b, y t ∈ ConfigurationField.collisionFree)
    (hlim : Tendsto y (𝓝[<] b) (𝓝 x)) (hx : x ∈ ConfigurationField.collisionFree) :
    ∃ c > b, ∃ v : ℝ → Configuration, (∀ t ∈ Ioo a b, v t = y t) ∧
      ∀ t ∈ Ioo a c, v t ∈ ConfigurationField.collisionFree ∧ HasDerivAt v (field (v t)) t := by
  obtain ⟨localCurve, hlocal_b, ε, hε, hlocal⟩ := field_exists_local_solution hx b
  obtain ⟨c, hbc, v, hagree, hv⟩ :=
    PDE.Analysis.Evolution.exists_right_extension_of_tendsto_of_local hab hy hlim
      (field_contDiffAt hx).continuousAt hε hlocal_b (fun t ht => (hlocal t ht).2)
  have hvb := hv b ⟨hab, hbc⟩
  have hvlim : Tendsto v (𝓝[<] b) (𝓝 x) := by
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hagree t ht).symm
  have hvlim' : Tendsto v (𝓝[<] b) (𝓝 (v b)) :=
    hvb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hvbx : v b = x := tendsto_nhds_unique hvlim' hvlim
  have hpreimage : {t : ℝ | v t ∈ ConfigurationField.collisionFree} ∈ 𝓝 b :=
    hvb.continuousAt (ConfigurationField.collisionFree_isOpen.mem_nhds (by rw [hvbx]; exact hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpreimage
  refine ⟨min c (b + δ / 2), lt_min hbc (by linarith), v, hagree, ?_⟩
  intro t ht
  have htc : t ∈ Ioo a c := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨?_, hv t htc⟩
  by_cases htb : t < b
  · rw [hagree t ⟨ht.1, htb⟩]
    exact hfree t ⟨ht.1, htb⟩
  · have hdist : dist t b < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt htb))]
      have := min_le_right c (b + δ / 2)
      linarith [ht.2]
    exact hball hdist

/-- A velocity bound on any left neighborhood of the endpoint gives the
actual Cauchy limit; no global C¹ assumption enters this argument. -/
theorem cauchy_map_of_bounded_velocity {y : ℝ → Configuration} {a b : ℝ} {M : ℝ≥0}
    (hab : a < b) (hy : ∀ t ∈ Ioo a b, HasDerivAt y (field (y t)) t)
    (hbound : ∀ t ∈ Ioo a b, ‖field (y t)‖ ≤ M) :
    Cauchy (map y (𝓝[<] b)) := by
  have hLip : LipschitzOnWith M y (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hy t ht).hasDerivWithinAt) (fun t ht => by exact_mod_cast hbound t ht)
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  have hd := (ht.comp tendsto_fst).dist (ht.comp tendsto_snd)
  have hzero : Tendsto (fun p : ℝ × ℝ => (M : ℝ) * dist p.1 p.2)
      ((𝓝[<] b) ×ˢ (𝓝[<] b)) (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, mul_zero] using hd.const_mul (M : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hzero
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT hab) (Ioo_mem_nhdsLT hab)] with p hp
  exact hLip.dist_le_mul p.1 hp.1 p.2 hp.2

/-- The quantitative initial margins already imply noncollision. -/
theorem initial_weak {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (h₁ : ‖d₁ x - perp e‖ ≤ 1 / 256) (h₂ : ‖d₂ x - -perp e‖ ≤ 1 / 256)
    (hparallel : 2 * K ≤ inner ℝ (q x) e)
    (htransverse : |inner ℝ (q x) (perp e)| ≤ K / 8) : WeakProvisional K e 0 x := by
  have hlen₁ := pair_norm_improvement he (h₁.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 128))
  have hlen₂ := pair_norm_improvement (e := -e) (by simpa only [norm_neg] using he)
    (by simpa only [perp_neg] using h₂.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 128))
  dsimp only [WeakProvisional]
  simp only [add_zero]
  exact ⟨⟨by linarith [hlen₁.1], by linarith [hlen₁.2]⟩,
    ⟨by linarith [hlen₂.1], by linarith [hlen₂.2]⟩, by linarith, by linarith⟩

theorem initial_collisionFree {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (h₁ : ‖d₁ x - perp e‖ ≤ 1 / 256) (h₂ : ‖d₂ x - -perp e‖ ≤ 1 / 256)
    (hparallel : 2 * K ≤ inner ℝ (q x) e)
    (htransverse : |inner ℝ (q x) (perp e)| ≤ K / 8) : x ∈ ConfigurationField.collisionFree := by
  have hsep := provisional_separation (by linarith : 16 ≤ K) (by norm_num : (0 : ℝ) ≤ 0) he
    (initial_weak hK he h₁ h₂ hparallel htransverse)
  intro i j hij
  exact sub_ne_zero.mp (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsep i j hij)))

/-- Actual initial margins prevent every finite positive endpoint. The
Cauchy argument uses the proved separation on (0,b); no future provisional
or separation assumption is added to the input. -/
theorem exists_right_extension_initial {y : ℝ → Configuration} {a b K : ℝ} {e : Plane}
    (ha : a < 0) (hb : 0 < b) (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (field (y t)) t)
    (hfree : ∀ t ∈ Ioo a b, y t ∈ ConfigurationField.collisionFree)
    (h₁ : ‖d₁ (y 0) - perp e‖ ≤ 1 / 256)
    (h₂ : ‖d₂ (y 0) - -perp e‖ ≤ 1 / 256)
    (hparallel : 2 * K ≤ inner ℝ (q (y 0)) e)
    (htransverse : |inner ℝ (q (y 0)) (perp e)| ≤ K / 8) :
    ∃ c > b, ∃ v : ℝ → Configuration, (∀ t ∈ Ioo a b, v t = y t) ∧
      ∀ t ∈ Ioo a c, v t ∈ ConfigurationField.collisionFree ∧ HasDerivAt v (field (v t)) t := by
  have hsep (t : ℝ) (ht : t ∈ Ioo 0 b) :
      ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y t i - y t j‖ := by
    have hsub : Icc 0 t ⊆ Ioo a b := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt ht.2⟩
    have hp := no_failure hK he ht.1.le (fun s hs => hy s (hsub hs))
      (fun s hs => hfree s (hsub hs)) h₁ h₂ hparallel htransverse
    exact provisional_separation (by linarith) ht.1.le he (hp t ⟨ht.1.le, le_rfl⟩).weaken
  have hcauchy := cauchy_map_of_bounded_velocity (M := 6) hb
    (fun t ht => hy t ⟨ha.trans ht.1, ht.2⟩)
    (fun t ht => by
      have h := field_norm_le (by norm_num : (0 : ℝ) < 1 / 2) (hsep t ht)
      norm_num at h
      exact h)
  obtain ⟨x, hlim⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  have hx : x ∈ ConfigurationField.collisionFree := by
    intro i j hij
    have hnorm : Tendsto (fun t => ‖y t i - y t j‖) (𝓝[<] b) (𝓝 ‖x i - x j‖) :=
      (((continuous_apply i).continuousAt.tendsto.comp hlim).sub
        ((continuous_apply j).continuousAt.tendsto.comp hlim)).norm
    have hle : (1 / 2 : ℝ) ≤ ‖x i - x j‖ := by
      apply ge_of_tendsto hnorm
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      exact hsep t ht i j hij
    exact sub_ne_zero.mp (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hle))
  exact exists_right_extension_of_tendsto (ha.trans hb) hy hfree hlim hx

/-- Actual local uniqueness propagates across any connected open time set. -/
theorem solution_eqOn {s : Set ℝ} {f g : ℝ → Configuration} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hf : ∀ t ∈ s, HasDerivAt f (field (f t)) t)
    (hg : ∀ t ∈ s, HasDerivAt g (field (g t)) t)
    (hfree : ∀ t ∈ s, f t ∈ ConfigurationField.collisionFree) (hbase : f t₀ = g t₀) :
    EqOn f g s := by
  let e : Set ℝ := {t | t ∈ s ∧ f t = g t}
  let n : Set ℝ := {t | t ∈ s ∧ f t ≠ g t}
  have he : IsOpen e := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hst : ∀ᶠ v in 𝓝 t, v ∈ s := hs.mem_nhds ht.1
    have heq := field_local_unique (hfree t ht.1) rfl ht.2.symm
      (hst.mono fun v hv => hf v hv) (hst.mono fun v hv => hg v hv)
    exact hst.and heq
  have hn : IsOpen n := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hst : ∀ᶠ v in 𝓝 t, v ∈ s := hs.mem_nhds ht.1
    have hne := ((hf t ht.1).continuousAt.sub (hg t ht.1).continuousAt).eventually_ne
      (sub_ne_zero.mpr ht.2)
    exact hst.and (hne.mono fun v hv => sub_ne_zero.mp hv)
  have hdis : Disjoint e n := disjoint_left.mpr fun _ he hn => hn.2 he.2
  have hcover : s ⊆ e ∪ n := by
    intro t ht
    by_cases heq : f t = g t
    · exact Or.inl ⟨ht, heq⟩
    · exact Or.inr ⟨ht, heq⟩
  have hsub := hsc.subset_left_of_subset_union he hn hdis hcover
    (show (s ∩ e).Nonempty from ⟨t₀, ht₀, ht₀, hbase⟩)
  exact fun t ht => (hsub ht).2

/-- A family of actual finite trajectories with a common initial state and
fixed left endpoint has a single compatible union trajectory. -/
theorem glue_family {ι : Type*} [Nonempty ι] {a : ℝ} {b : ι → ℝ}
    {f : ι → ℝ → Configuration} {x : Configuration}
    (ha : a < 0) (hb : ∀ i, 0 < b i) (hf₀ : ∀ i, f i 0 = x)
    (hf : ∀ i t, t ∈ Ioo a (b i) →
      f i t ∈ ConfigurationField.collisionFree ∧ HasDerivAt (f i) (field (f i t)) t) :
    ∃ u : ℝ → Configuration, u 0 = x ∧
      (∀ i, EqOn u (f i) (Ioo a (b i))) ∧
        ∀ t, (∃ i, t ∈ Ioo a (b i)) →
          u t ∈ ConfigurationField.collisionFree ∧ HasDerivAt u (field (u t)) t := by
  classical
  have hagree (i j : ι) : EqOn (f i) (f j) (Ioo a (min (b i) (b j))) := by
    have hsubi : Ioo a (min (b i) (b j)) ⊆ Ioo a (b i) :=
      fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hsubj : Ioo a (min (b i) (b j)) ⊆ Ioo a (b j) :=
      fun t ht => ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    exact solution_eqOn isOpen_Ioo isPreconnected_Ioo ⟨ha, lt_min (hb i) (hb j)⟩
      (fun t ht => (hf i t (hsubi ht)).2) (fun t ht => (hf j t (hsubj ht)).2)
      (fun t ht => (hf i t (hsubi ht)).1) ((hf₀ i).trans (hf₀ j).symm)
  let u : ℝ → Configuration := fun t =>
    if ht : ∃ i, t ∈ Ioo a (b i) then f (Classical.choose ht) t else x
  have hueq (i : ι) (t : ℝ) (ht : t ∈ Ioo a (b i)) : u t = f i t := by
    have hex : ∃ j, t ∈ Ioo a (b j) := ⟨i, ht⟩
    rw [show u t = f (Classical.choose hex) t by simp only [u, dif_pos hex]]
    exact hagree (Classical.choose hex) i
      ⟨ht.1, lt_min (Classical.choose_spec hex).2 ht.2⟩
  refine ⟨u, ?_, hueq, ?_⟩
  · let i : ι := Classical.choice inferInstance
    exact (hueq i 0 ⟨ha, hb i⟩).trans (hf₀ i)
  · intro t ht
    obtain ⟨i, hi⟩ := ht
    have heq : u =ᶠ[𝓝 t] f i :=
      (show ∀ᶠ v in 𝓝 t, v ∈ Ioo a (b i) from isOpen_Ioo.mem_nhds hi).mono
        fun v hv => hueq i v hv
    exact ⟨hueq i t hi ▸ (hf i t hi).1,
      ((hf i t hi).2.congr_of_eventuallyEq heq).congr_deriv (by rw [hueq i t hi])⟩

/-- The full four-vortex field has an actual global forward solution from
the quantitative initial outgoing margins. Uniform separation and every
strict provisional inequality are conclusions. There is no hypothesis on
future branch membership, crossings, or a global regularized field. -/
theorem exists_global_forward {x : Configuration} {K : ℝ} {e : Plane}
    (hK : 128 ≤ K) (he : ‖e‖ = 1)
    (h₁ : ‖d₁ x - perp e‖ ≤ 1 / 256) (h₂ : ‖d₂ x - -perp e‖ ≤ 1 / 256)
    (hparallel : 2 * K ≤ inner ℝ (q x) e)
    (htransverse : |inner ℝ (q x) (perp e)| ≤ K / 8) :
    ∃ ε > 0, ∃ y : ℝ → Configuration, y 0 = x ∧
      (∀ t ∈ Ioi (-ε), y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t) ∧
      ∀ t ∈ Ici 0, Provisional K e t (y t) ∧
        ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y t i - y t j‖ := by
  classical
  have hx := initial_collisionFree hK he h₁ h₂ hparallel htransverse
  obtain ⟨f₀, hf₀, ε, hε, hf⟩ := field_exists_local_solution hx 0
  simp only [zero_sub, zero_add] at hf
  let B : Set ℝ := {b | 0 < b ∧ ∃ f : ℝ → Configuration, f 0 = x ∧
    ∀ t ∈ Ioo (-ε) b, f t ∈ ConfigurationField.collisionFree ∧ HasDerivAt f (field (f t)) t}
  have hεB : ε ∈ B := ⟨hε, f₀, hf₀, hf⟩
  have hBne : B.Nonempty := ⟨ε, hεB⟩
  let : Nonempty B := ⟨⟨ε, hεB⟩⟩
  let f : B → ℝ → Configuration := fun b => Classical.choose b.property.2
  have hfprop (b : B) : f b 0 = x ∧ ∀ t ∈ Ioo (-ε) (b : ℝ),
      f b t ∈ ConfigurationField.collisionFree ∧ HasDerivAt (f b) (field (f b t)) t :=
    Classical.choose_spec b.property.2
  obtain ⟨y, hy₀, _, hy⟩ := glue_family (neg_neg_of_pos hε)
    (fun b : B => b.property.1) (fun b => (hfprop b).1)
    (fun b t ht => (hfprop b).2 t ht)
  have hunbounded : ¬ BddAbove B := by
    intro hbounded
    have hsup : 0 < sSup B := hε.trans_le (le_csSup hbounded hεB)
    have hdom (t : ℝ) (ht : t ∈ Ioo (-ε) (sSup B)) :
        ∃ b : B, t ∈ Ioo (-ε) (b : ℝ) := by
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hBne ht.2
      exact ⟨⟨b, hb⟩, ht.1, htb⟩
    obtain ⟨c, hc, v, hveq, hv⟩ := exists_right_extension_initial (neg_neg_of_pos hε) hsup hK he
      (fun t ht => (hy t (hdom t ht)).2) (fun t ht => (hy t (hdom t ht)).1)
      (by simpa only [hy₀] using h₁) (by simpa only [hy₀] using h₂)
      (by simpa only [hy₀] using hparallel) (by simpa only [hy₀] using htransverse)
    have hcB : c ∈ B := ⟨hsup.trans hc, v,
      (hveq 0 ⟨neg_neg_of_pos hε, hsup⟩).trans hy₀, hv⟩
    exact (not_lt_of_ge (le_csSup hbounded hcB)) hc
  have hfull (t : ℝ) (ht : t ∈ Ioi (-ε)) :
      y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t := by
    obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hunbounded t
    exact hy t ⟨⟨b, hb⟩, ht, htb⟩
  refine ⟨ε, hε, y, hy₀, hfull, ?_⟩
  intro t ht
  have hsub : Icc 0 t ⊆ Ioi (-ε) := fun s hs => (neg_neg_of_pos hε).trans_le hs.1
  have hp := no_failure hK he ht (fun s hs => (hfull s (hsub hs)).2)
    (fun s hs => (hfull s (hsub hs)).1)
    (by simpa only [hy₀] using h₁) (by simpa only [hy₀] using h₂)
    (by simpa only [hy₀] using hparallel) (by simpa only [hy₀] using htransverse)
  have hpt := hp t ⟨ht, le_rfl⟩
  exact ⟨hpt, provisional_separation (by linarith : 16 ≤ K) ht he hpt.weaken⟩

end EulerLean.Vortex.NeighborContinuation
