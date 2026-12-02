import EulerLean.Euler.IntervalFlow
import EulerLean.Euler.WeightedLpInterpolation
import EulerLean.Euler.CanonicalLogLipschitz
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong density paths from actual regular Lagrangian transport

Common-label absolute continuity gives continuity in time almost everywhere
in the labels. It does not assert continuity in space or continuity of the
inverse maps. Measure preservation fixes the integral of each composed norm.
A genuine dominated-convergence argument and density of bounded continuous
functions therefore give strong L1 continuity of forward composition.
Exact transport and the isometry of composition transfer it to the actual
transported density classes. No velocity bound or Osgood assumption is used.

For bounded L1 initial data, an actual power majorant gives every finite
higher membership. Conservation bounds the higher norm of time increments;
proved weighted interpolation upgrades L1 continuity to every finite p>1,
including three. No strong L-infinity continuity, joint density representative
measurability, or Euler equation is inferred from these class statements.
-/

noncomputable section
namespace EulerLean.Flow.RegularFlowStrongTransport

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A proved Scheffe-type argument for normed functions. The nonnegative
triangle deficit is bounded by twice the FIXED integrable limiting norm. -/
theorem tendsto_integral_norm_sub_of_norm_integral_eq
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {m : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → E} {g : α → E}
    (hf : ∀ i, Integrable (f i) m) (hg : Integrable g m)
    (hnorm : ∀ i, (∫ a, ‖f i a‖ ∂m) = ∫ a, ‖g a‖ ∂m)
    (hlim : ∀ᵐ a ∂m, Tendsto (fun i => f i a) l (𝓝 (g a))) :
    Tendsto (fun i => ∫ a, ‖f i a - g a‖ ∂m) l (𝓝 0) := by
  let D : ι → α → ℝ := fun i a => ‖f i a‖ + ‖g a‖ - ‖f i a - g a‖
  have hD (i : ι) : Integrable (D i) m :=
    ((hf i).norm.add hg.norm).sub ((hf i).sub hg).norm
  have hbound (i : ι) : ∀ᵐ a ∂m, ‖D i a‖ ≤ 2 * ‖g a‖ := by
    filter_upwards [] with a
    have hnonneg : 0 ≤ D i a := sub_nonneg.mpr (norm_sub_le _ _)
    rw [Real.norm_of_nonneg hnonneg]
    have h := norm_sub_norm_le (f i a) (g a)
    dsimp [D]
    linarith
  have hconv : Tendsto (fun i => ∫ a, D i a ∂m) l (𝓝 (∫ a, 2 * ‖g a‖ ∂m)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => 2 * ‖g a‖)
      (Eventually.of_forall fun i => (hD i).aestronglyMeasurable)
      (Eventually.of_forall hbound) (hg.norm.const_mul 2)
    filter_upwards [hlim] with a ha
    simpa only [D, sub_self, norm_zero, sub_zero, two_mul] using
      (ha.norm.add_const ‖g a‖).sub ((ha.sub_const (g a)).norm)
  have heq (i : ι) : (∫ a, ‖f i a - g a‖ ∂m) =
      (∫ a, 2 * ‖g a‖ ∂m) - ∫ a, D i a ∂m := by
    have hDi := integral_sub ((hf i).norm.add hg.norm) ((hf i).sub hg).norm
    have hAi := integral_add (hf i).norm hg.norm
    simp only [Pi.add_apply, Pi.sub_apply] at hDi hAi
    rw [integral_const_mul, show (∫ a, D i a ∂m) =
      ((∫ a, ‖f i a‖ ∂m) + ∫ a, ‖g a‖ ∂m) - ∫ a, ‖f i a - g a‖ ∂m from
        hDi.trans (congrArg (fun z => z - ∫ a, ‖f i a - g a‖ ∂m) hAi), hnorm i]
    ring
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ι => ∫ a, 2 * ‖g a‖ ∂m) l
    (𝓝 (∫ a, 2 * ‖g a‖ ∂m))).sub hconv
  simpa only [← heq, sub_self] using hh

/-- The actual AC trajectories restrict to continuous paths on the
physical closed-time subtype, on the SAME conull set of labels. -/
theorem continuous_trajectories {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y) :
    ∀ᵐ a ∂(volume : Measure ℂ), Continuous (fun t : Icc (0 : ℝ) T => X t a) := by
  filter_upwards [hflow.trajectories] with a ha
  exact continuousOn_iff_continuous_domRestrict.mp
    (ha.1.continuousOn.mono Icc_subset_uIcc)

/-- Continuous integrable spatial functions have genuine strong L1
composition paths even when every spatial flow map is merely measurable. -/
theorem continuous_toLp_comp_one_of_continuous {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {g : ℂ → ℝ} (hg : Integrable g volume) (hgc : Continuous g) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      ((hflow.inverse_at t t.property).measurePreserving.integrable_comp_of_integrable hg).toL1
        (fun a => g (X t a))) := by
  have hm (t : Icc (0 : ℝ) T) : Integrable (fun a => g (X t a)) volume :=
    (hflow.inverse_at t t.property).measurePreserving.integrable_comp_of_integrable hg
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (s : Icc (0 : ℝ) T) : (∫ a : ℂ, ‖g (X s a)‖) = ∫ a : ℂ, ‖g (X t a)‖ := by
    have integral_norm (q : Icc (0 : ℝ) T) : (∫ a : ℂ, ‖g (X q a)‖) = ∫ a : ℂ, ‖g a‖ := by
      have hmp := (hflow.inverse_at q q.property).measurePreserving
      have hmap := integral_map (μ := (volume : Measure ℂ)) (φ := X q)
        (f := fun a : ℂ => ‖g a‖) hmp.measurable.aemeasurable
        (by simpa only [hmp.map_eq] using hg.norm.aestronglyMeasurable)
      simpa only [hmp.map_eq] using hmap.symm
    exact (integral_norm s).trans (integral_norm t).symm
  have hlim : ∀ᵐ a ∂(volume : Measure ℂ),
      Tendsto (fun s : Icc (0 : ℝ) T => g (X s a)) (𝓝 t) (𝓝 (g (X t a))) := by
    filter_upwards [continuous_trajectories hflow] with a ha
    exact (hgc.comp ha).tendsto t
  have h := tendsto_integral_norm_sub_of_norm_integral_eq hm (hm t) hnorm hlim
  simpa only [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, Pi.sub_apply] using h

/-- Density approximation and the actual composition isometries extend
strong L1 composition continuity to EVERY L1 class. -/
theorem continuous_compMeasurePreserving_one {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y) (f : Lp ℝ 1 (volume : Measure ℂ)) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      Lp.compMeasurePreserving (X t) (hflow.inverse_at t t.property).measurePreserving f) := by
  let F : Lp ℝ 1 (volume : Measure ℂ) × Icc (0 : ℝ) T → Lp ℝ 1 (volume : Measure ℂ) :=
    fun p => Lp.compMeasurePreserving (X p.2) (hflow.inverse_at p.2 p.2.property).measurePreserving p.1
  have hc : Continuous F := by
    apply continuous_prod_of_dense_continuous_lipschitzWith F 1
      (Lp.boundedContinuousFunction_dense ℝ (volume : Measure ℂ) (by simp))
    · intro g hg
      obtain ⟨g₀, hg₀⟩ := Lp.mem_boundedContinuousFunction_iff.mp hg
      have heq : (g : ℂ → ℝ) =ᵐ[volume] g₀ := by
        have h := g₀.toContinuousMap.coeFn_toAEEqFun (volume : Measure ℂ)
        rw [hg₀] at h
        exact h
      have hm : MemLp g₀ 1 volume := (memLp_congr_ae heq).mp (Lp.memLp g)
      have he : hm.toLp g₀ = g := Lp.ext (hm.coeFn_toLp.trans heq.symm)
      subst g
      convert! continuous_toLp_comp_one_of_continuous hflow
        (memLp_one_iff_integrable.mp hm) g₀.continuous using 1
    · intro t
      exact (Lp.isometry_compMeasurePreserving (hflow.inverse_at t t.property).measurePreserving).lipschitz
  exact hc.comp (continuous_const.prodMk continuous_id)

/-- Actual inverse measure preservation and exact transport supply current
membership and conserved extended seminorms, including the endpoint infinity. -/
theorem memLp_and_eLpNorm_at {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    {p : ℝ≥0∞} (hμ₀ : MemLp μ₀ p volume) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (μ t) p volume ∧ eLpNorm (μ t) p volume = eLpNorm μ₀ p volume := by
  have hinv := hflow.inverse_at t ht
  have he : μ t =ᵐ[volume] μ₀ ∘ Y t := (hinv.transport_iff (μ t) μ₀).mp (htransport t ht)
  exact ⟨(memLp_congr_ae he).mpr (hμ₀.comp_measurePreserving hinv.inverse_measurePreserving),
    (eLpNorm_congr_ae he).trans
      (eLpNorm_comp_measurePreserving hμ₀.aestronglyMeasurable hinv.inverse_measurePreserving)⟩

/-- The actual transported L1 classes are continuous on the entire closed
physical interval. No inverse-map continuity or velocity bound is needed. -/
theorem continuous_toLp_one {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (hμ₀ : MemLp μ₀ 1 volume) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      ((memLp_and_eLpNorm_at hflow htransport hμ₀ t t.property).1).toLp (μ t)) := by
  let m (t : Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (memLp_and_eLpNorm_at hflow htransport hμ₀ t t.property).1
  let A (t : Icc (0 : ℝ) T) :=
    Lp.compMeasurePreserving (E := ℝ) (p := 1) (X t)
      (hflow.inverse_at t t.property).measurePreserving
  have htr (t : Icc (0 : ℝ) T) : A t ((m t).toLp (μ t)) = hμ₀.toLp μ₀ := by
    change Lp.compMeasurePreserving _ _ _ = _
    rw [Lp.toLp_compMeasurePreserving]
    have he : (fun a => μ t (X t a)) =ᵐ[volume] μ₀ := htransport t t.property
    exact Lp.ext (((m t).comp_measurePreserving
      (hflow.inverse_at t t.property).measurePreserving).coeFn_toLp.trans
        (he.trans hμ₀.coeFn_toLp.symm))
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun s : Icc (0 : ℝ) T => A s ((m t).toLp (μ t))) :=
    continuous_compMeasurePreserving_one hflow ((m t).toLp (μ t))
  have hn (s : Icc (0 : ℝ) T) :
      ‖(m s).toLp (μ s) - (m t).toLp (μ t)‖ =
        ‖hμ₀.toLp μ₀ - A s ((m t).toLp (μ t))‖ := by
    rw [← Lp.norm_compMeasurePreserving
      ((m s).toLp (μ s) - (m t).toLp (μ t))
        (hflow.inverse_at s s.property).measurePreserving]
    change ‖A s (_ - _)‖ = _
    rw [map_sub, htr s]
  have hlim := (((continuous_const : Continuous
    (fun _ : Icc (0 : ℝ) T => hμ₀.toLp μ₀)).sub hc).norm).tendsto t
  simp only [Pi.sub_apply] at hlim
  rw [htr t, sub_self, norm_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun s => (hn s).symm)

/-- L1 and a genuine finite essential supremum give every finite real
exponent at least one, by an actual integrable power majorant. -/
theorem memLp_of_one_top {f : ℂ → ℝ} (h1 : MemLp f 1 volume)
    (hTop : MemLp f ⊤ volume) {p : ℝ} (hp : 1 ≤ p) :
    MemLp f (ENNReal.ofReal p) volume := by
  let M := (eLpNorm f ⊤ volume).toReal
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpower : AEStronglyMeasurable (fun x => ‖f x‖ ^ p) volume :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable h1.aestronglyMeasurable.norm
  have hint : Integrable (fun x => ‖f x‖ ^ p) volume := by
    apply ((memLp_one_iff_integrable.mp h1).norm.const_mul (M ^ (p - 1))).mono' hpower
    filter_upwards [EulerLean.Euler.norm_ae_le_eLpNorm_top_toReal hTop] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hz : ‖f x‖ = 0
    · simp only [hz, Real.zero_rpow hp0.ne', mul_zero, le_refl]
    · have hpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      calc
        ‖f x‖ ^ p = ‖f x‖ ^ (p - 1) * ‖f x‖ := by
          calc
            _ = ‖f x‖ ^ ((p - 1) + 1) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ M ^ (p - 1) * ‖f x‖ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hp)) (norm_nonneg _)
  apply (integrable_norm_rpow_iff h1.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp0.le] using hint

/-- Bounded L1 data have genuine strong paths at every finite real p>1.
The higher norm used in interpolation is DERIVED and conserved, rather
than supplied as a path or current regularity assumption. -/
theorem continuous_toLp_ofReal_gt_one {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    {p : ℝ} (hp : 1 < p) :
    by
      let : Fact (1 ≤ ENNReal.ofReal p) := ⟨EulerLean.Euler.one_le_ofReal_of_one_lt hp⟩
      exact Continuous (fun t : Icc (0 : ℝ) T =>
        ((memLp_and_eLpNorm_at hflow htransport (memLp_of_one_top h1 hTop hp.le) t t.property).1).toLp (μ t)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨EulerLean.Euler.one_le_ofReal_of_one_lt hp⟩
  let q := p + 1
  have hpq : p < q := lt_add_one p
  have hq : 1 ≤ ENNReal.ofReal q := EulerLean.Euler.one_le_ofReal_of_one_lt (hp.trans hpq)
  have hq₀ : MemLp μ₀ (ENNReal.ofReal q) volume := memLp_of_one_top h1 hTop (hp.trans hpq).le
  let Q := (eLpNorm μ₀ (ENNReal.ofReal q) volume).toReal
  let θ := (q - p) / (p * (q - 1))
  obtain ⟨hθ, hθ1, _⟩ := EulerLean.Euler.source_interpolation_weight hp hpq
  have m1 (t : Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (memLp_and_eLpNorm_at hflow htransport h1 t t.property).1
  have mp (t : Icc (0 : ℝ) T) : MemLp (μ t) (ENNReal.ofReal p) volume :=
    (memLp_and_eLpNorm_at hflow htransport (memLp_of_one_top h1 hTop hp.le) t t.property).1
  have mq (t : Icc (0 : ℝ) T) : MemLp (μ t) (ENNReal.ofReal q) volume :=
    (memLp_and_eLpNorm_at hflow htransport hq₀ t t.property).1
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff (s : Icc (0 : ℝ) T) :
      (eLpNorm (fun x => μ s x - μ t x) (ENNReal.ofReal q) volume).toReal ≤ 2 * Q := by
    have hb := eLpNorm_sub_le (mq s).aestronglyMeasurable (mq t).aestronglyMeasurable hq
    rw [(memLp_and_eLpNorm_at hflow htransport hq₀ s s.property).2,
      (memLp_and_eLpNorm_at hflow htransport hq₀ t t.property).2] at hb
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq₀.eLpNorm_ne_top, hq₀.eLpNorm_ne_top⟩) hb
    simpa only [ENNReal.toReal_add hq₀.eLpNorm_ne_top hq₀.eLpNorm_ne_top, two_mul, Q, Pi.sub_def] using h
  have h1lim : Tendsto (fun s : Icc (0 : ℝ) T =>
      (eLpNorm (fun x => μ s x - μ t x) 1 volume).toReal) (𝓝 t) (𝓝 0) := by
    have h := (((continuous_toLp_one hflow htransport h1).tendsto t).sub_const
      ((m1 t).toLp (μ t))).norm
    simpa only [sub_self, norm_zero, ← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using h
  have hsmall : Tendsto (fun s : Icc (0 : ℝ) T =>
      (eLpNorm (fun x => μ s x - μ t x) 1 volume).toReal ^ θ * (2 * Q) ^ (1 - θ))
      (𝓝 t) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hθ.le).tendsto 0).comp h1lim
    simpa only [Real.zero_rpow hθ.ne', zero_mul, θ, Function.comp_def] using h.mul_const ((2 * Q) ^ (1 - θ))
  have hlim : Tendsto (fun s : Icc (0 : ℝ) T =>
      (eLpNorm (fun x => μ s x - μ t x) (ENNReal.ofReal p) volume).toReal) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hsmall
    intro s
    have h := EulerLean.Euler.eLpNorm_toReal_source_interpolation hp hpq
      ((m1 s).sub (m1 t)) ((mq s).sub (mq t))
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (hdiff s) (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  simpa only [← MemLp.toLp_sub, Lp.norm_toLp, Pi.sub_def] using hlim

/-- In particular the actual L1 and L3 paths required by canonical-field
regularity follow from only the actual bounded initial density. -/
theorem continuous_toLp_three {T : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (htransport : ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) :
    by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T =>
        ((memLp_and_eLpNorm_at hflow htransport
          (by simpa using memLp_of_one_top h1 hTop (by norm_num : (1 : ℝ) ≤ 3)) t t.property).1).toLp (μ t)) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : 1 < (3 : ℝ) := by norm_num
  have mp (s : Icc (0 : ℝ) T) : MemLp (μ s) (ENNReal.ofReal 3) volume :=
    (memLp_and_eLpNorm_at hflow htransport (memLp_of_one_top h1 hTop hp.le) s s.property).1
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 3) := ⟨EulerLean.Euler.one_le_ofReal_of_one_lt hp⟩
  have h := (((continuous_toLp_ofReal_gt_one hflow htransport h1 hTop hp).tendsto t).sub_const
    ((mp t).toLp (μ t))).norm
  simpa only [sub_self, norm_zero, ← MemLp.toLp_sub, Lp.norm_toLp,
    ENNReal.ofReal_ofNat, Pi.sub_def] using h

end EulerLean.Flow.RegularFlowStrongTransport
