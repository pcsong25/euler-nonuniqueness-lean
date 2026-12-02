import EulerLean.Euler.CompositionEstimate
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Genuine bounded finite-measure maps: measure Cauchy to complete L1 paths

Every slice has actual finite L1 membership from a measurable map and a true
uniform norm bound. The existing genuine exceptional-set integral split, with
positive thresholds chosen from the prescribed norm tolerance, upgrades uniform
Cauchy-in-measure to uniform Cauchy in the actual L1 quotient. Raw measure bounds
and genuine finite norm guards precede every toReal operation.

The actual complete space C(I,L1) supplies a continuous WHOLE-sequence limit
uniformly over every compact time parameter. One theorem derives approximate
path continuity and preserves the common Lipschitz constant from actual a.e.
pointwise temporal bounds. The separate inverse-map version requires only actual
continuity of EACH approximate L1 path, and claims no common inverse temporal
Lipschitz bound. A speed bound for forward trajectories must never be transferred
to inverse time regularity without proof.

These are genuine finite-measure analytic lemmas. Actual flow applications must
derive the image bounds, measure-Cauchy control and approximate time regularity.
No limiting flow, joint representative, MP, inverse identity or ODE is assumed
or concluded by this complete-space step alone.
-/

noncomputable section
namespace EulerLean.Euler.BoundedMapCauchy
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

variable {α I : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {f : ℕ → I → α → Plane} {B : ℝ}

/-- Genuine finite-measure L1 membership precedes every real L1 norm. -/
theorem memLp_one (hm : ∀ n i, Measurable (f n i))
    (hb : ∀ n i, ∀ᵐ x ∂μ, ‖f n i x‖ ≤ B) (n : ℕ) (i : I) : MemLp (f n i) 1 μ :=
  MemLp.of_bound (hm n i).aestronglyMeasurable B (hb n i)

/-- An actual uniform bound and actual uniform Cauchy-in-measure imply
uniform Cauchy in the COMPLETE L1 quotient, with all finite guards proved first. -/
theorem uniform_l1_cauchy (hB : 0 ≤ B) (hm : ∀ n i, Measurable (f n i))
    (hb : ∀ n i, ∀ᵐ x ∂μ, ‖f n i x‖ ≤ B)
    (hc : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ i,
      μ {x | ε < ‖f n i x-f m i x‖} < ENNReal.ofReal η) :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ i,
      ‖(memLp_one hm hb n i).toLp (f n i)-(memLp_one hm hb m i).toLp (f m i)‖ < δ := by
  intro δ hδ
  let M : ℝ := (μ univ).toReal
  let ε : ℝ := δ/(4*(M+1))
  let η : ℝ := δ/(4*(2*B+1))
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N,hN⟩ := hc ε hε η hη
  refine ⟨N,fun n hn m hmn i ↦ ?_⟩
  let S : Set α := {x | ε < ‖f n i x-f m i x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hm n i).sub (hm m i)).norm
  have hbig : ∀ᵐ x ∂μ, ‖f n i x-f m i x‖ ≤ 2*B := by
    filter_upwards [hb n i,hb m i] with x hx hy
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have he := eLpNorm_toReal_rpow_le_exceptional_set
    ((hm n i).aestronglyMeasurable.sub (hm m i).aestronglyMeasurable) hS
    (by norm_num : (0:ℝ)<1) hε.le (by positivity : (0:ℝ)≤2*B)
    (Eventually.of_forall fun x hx ↦ le_of_not_gt hx) hbig
  have hsn : (μ S).toReal < η := ENNReal.toReal_lt_of_lt_ofReal (hN n hn m hmn i)
  have hfirst : M*ε ≤ δ/4 := by
    calc
      _ ≤ (M+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = _ := by dsimp only [ε]; field_simp
  have hsecond : (μ S).toReal*(2*B) ≤ δ/4 := by
    calc
      _ ≤ η*(2*B) := mul_le_mul_of_nonneg_right hsn.le (by positivity)
      _ ≤ η*(2*B+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := by dsimp only [η]; field_simp
  rw [← MemLp.toLp_sub (memLp_one hm hb n i) (memLp_one hm hb m i),Lp.norm_toLp]
  have he' : (eLpNorm (f n i-f m i) 1 μ).toReal ≤ M*ε+(μ S).toReal*(2*B) := by
    simpa only [ENNReal.ofReal_one,Real.rpow_one] using he.2
  exact he'.trans_lt (by linarith)

/-- Actual pointwise temporal Lipschitz bounds give continuous L1-valued
paths; complete C(I,L1) then supplies ONE uniform-in-time limit of the WHOLE sequence. -/
theorem exists_continuous_l1_limit [PseudoMetricSpace I] [CompactSpace I]
    (hB : 0 ≤ B) (hm : ∀ n i, Measurable (f n i))
    (hb : ∀ n i, ∀ᵐ x ∂μ, ‖f n i x‖ ≤ B) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ n i j, ∀ᵐ x ∂μ, ‖f n i x-f n j x‖ ≤ L*dist i j)
    (hc : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ i,
      μ {x | ε < ‖f n i x-f m i x‖} < ENNReal.ofReal η) :
    ∃ F : C(I,Lp Plane 1 μ),
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ i,
        ‖(memLp_one hm hb n i).toLp (f n i)-F i‖ < δ) ∧
      LipschitzWith (((μ univ).toReal*L).toNNReal) F := by
  let K : ℝ := (μ univ).toReal*L
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg hL
  have hn (n : ℕ) (i j : I) :
      ‖(memLp_one hm hb n i).toLp (f n i)-(memLp_one hm hb n j).toLp (f n j)‖ ≤ K*dist i j := by
    have hi := memLp_one hm hb n i
    have hj := memLp_one hm hb n j
    have hd : Integrable (f n i-f n j) μ := memLp_one_iff_integrable.mp (hi.sub hj)
    rw [← MemLp.toLp_sub hi hj,Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable]
    calc
      _ ≤ ∫ x, L*dist i j ∂μ := integral_mono_ae hd.norm (integrable_const _) (hLip n i j)
      _ = _ := by rw [integral_const]; dsimp only [K]; simp only [smul_eq_mul,measureReal_def]; ring
  have hnLip (n : ℕ) : LipschitzWith K.toNNReal (fun i ↦ (memLp_one hm hb n i).toLp (f n i)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro i j
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hK] using hn n i j
  let fn : ℕ → C(I,Lp Plane 1 μ) := fun n ↦ ⟨fun i ↦ (memLp_one hm hb n i).toLp (f n i),
    (hnLip n).continuous⟩
  have hC : CauchySeq fn := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := uniform_l1_cauchy hB hm hb hc (δ/2) (half_pos hδ)
    refine ⟨N,fun n hn m hmn ↦ ?_⟩
    apply lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hδ).le).mpr ?_) (half_lt_self hδ)
    intro i
    simpa only [fn,ContinuousMap.coe_mk,dist_eq_norm] using (hN n hn m hmn i).le
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hC
  have hval (i : I) : Tendsto (fun n ↦ fn n i) atTop (𝓝 (F i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ContinuousMap.dist_apply_le_dist i)
      (tendsto_iff_dist_tendsto_zero.mp hF)
  refine ⟨F,?_,?_⟩
  · intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hF δ hδ] with n hn i
    have hi : dist (fn n i) (F i) ≤ dist (fn n) F := ContinuousMap.dist_apply_le_dist i
    simpa only [fn,ContinuousMap.coe_mk,dist_eq_norm] using hi.trans_lt hn
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro i j
    exact le_of_tendsto ((hval i).dist (hval j))
      (Eventually.of_forall fun n ↦ (hnLip n).dist_le_mul i j)

/-- For inverse maps, actual continuity of EACH approximate L1 path suffices;
no uniform temporal Lipschitz bound for inverse maps is assumed or inferred. -/
theorem exists_continuous_l1_limit_of_continuous [TopologicalSpace I] [CompactSpace I]
    (hB : 0 ≤ B) (hm : ∀ n i, Measurable (f n i))
    (hb : ∀ n i, ∀ᵐ x ∂μ, ‖f n i x‖ ≤ B)
    (hcont : ∀ n, Continuous (fun i ↦ (memLp_one hm hb n i).toLp (f n i)))
    (hc : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ i,
      μ {x | ε < ‖f n i x-f m i x‖} < ENNReal.ofReal η) :
    ∃ F : C(I,Lp Plane 1 μ), ∀ δ > 0, ∀ᶠ n in atTop, ∀ i,
      ‖(memLp_one hm hb n i).toLp (f n i)-F i‖ < δ := by
  let fn : ℕ → C(I,Lp Plane 1 μ) := fun n ↦
    ⟨fun i ↦ (memLp_one hm hb n i).toLp (f n i),hcont n⟩
  have hC : CauchySeq fn := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := uniform_l1_cauchy hB hm hb hc (δ/2) (half_pos hδ)
    refine ⟨N,fun n hn m hmn ↦ ?_⟩
    apply lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hδ).le).mpr ?_) (half_lt_self hδ)
    intro i
    simpa only [fn,ContinuousMap.coe_mk,dist_eq_norm] using (hN n hn m hmn i).le
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨F,fun δ hδ ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hF δ hδ] with n hn i
  have hi : dist (fn n i) (F i) ≤ dist (fn n) F := ContinuousMap.dist_apply_le_dist i
  simpa only [fn,ContinuousMap.coe_mk,dist_eq_norm] using hi.trans_lt hn

end EulerLean.Euler.BoundedMapCauchy
