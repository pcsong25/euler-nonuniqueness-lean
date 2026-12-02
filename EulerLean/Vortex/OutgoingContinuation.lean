import EulerLean.Imported.LeanPDE.MaximalContinuation
import EulerLean.Vortex.FieldSmooth
import EulerLean.Vortex.Outgoing
import EulerLean.Foundation.KernelIntegrability

/-!
# Finite-endpoint continuation of the actual isolated vortex ODE

Source: the continuation prerequisite in Proposition 2.2, PDF pages 14–15.
The isolated field is singular at collisions. Only smoothness at a proved
collision-free limiting state is used; the imported global-C¹ convenience
lemmas are not applied to this field. This does not construct a maximal orbit
or assert a global outgoing evolution.
-/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace EulerLean.Vortex.OutgoingContinuation

/-- A continuous measure of distance from all four collision conditions. -/
def clearance (x : VortexState) : ℝ :=
  min ‖x.1‖ (min ‖x.2‖ (min ‖x.1 - x.2‖ ‖x.1 + x.2‖))

theorem clearance_continuous : Continuous clearance :=
  continuous_fst.norm.min (continuous_snd.norm.min
    ((continuous_fst.sub continuous_snd).norm.min (continuous_fst.add continuous_snd).norm))

theorem clearance_pos_iff (x : VortexState) : 0 < clearance x ↔ x ∈ collisionFree := by
  simp only [clearance, lt_min_iff, norm_pos_iff, collisionFree, mem_ofPred_eq]

/-- Uniform noncollision bounds the actual velocity, even when positions are unbounded. -/
theorem isolatedField_norm_le {x : VortexState} {η : ℝ} (hη : 0 < η) (hsep : η ≤ clearance x) :
    ‖isolatedField x‖ ≤ 3 / η := by
  simp only [clearance, le_min_iff] at hsep
  obtain ⟨hz, hw, hm, hp⟩ := hsep
  have hk {y : Plane} (hy : η ≤ ‖y‖) : ‖kernel y‖ ≤ 1 / η := by
    rw [norm_kernel]
    simpa only [one_div] using one_div_le_one_div_of_le hη hy
  have h2z : η ≤ ‖2 * x.1‖ := by rw [norm_mul]; norm_num; linarith
  have h2w : η ≤ ‖2 * x.2‖ := by rw [norm_mul]; norm_num; linarith
  have hwm : η ≤ ‖x.2 - x.1‖ := by rw [norm_sub_rev]; exact hm
  have hwp : η ≤ ‖x.2 + x.1‖ := by rw [add_comm]; exact hp
  have hpositive : ‖positiveVelocity x.1 x.2‖ ≤ 3 / η := by
    unfold positiveVelocity
    have h1 := norm_sub_le (kernel (2 * x.1) - kernel (x.1 - x.2)) (kernel (x.1 + x.2))
    have h2 := norm_sub_le (kernel (2 * x.1)) (kernel (x.1 - x.2))
    calc
      _ ≤ ‖kernel (2 * x.1)‖ + ‖kernel (x.1 - x.2)‖ + ‖kernel (x.1 + x.2)‖ := by linarith
      _ ≤ 1 / η + 1 / η + 1 / η := add_le_add (add_le_add (hk h2z) (hk hm)) (hk hp)
      _ = _ := by ring
  have hnegative : ‖negativeVelocity x.1 x.2‖ ≤ 3 / η := by
    unfold negativeVelocity
    have h1 := norm_add_le (-kernel (2 * x.2) + kernel (x.2 - x.1)) (kernel (x.2 + x.1))
    have h2 := norm_add_le (-kernel (2 * x.2)) (kernel (x.2 - x.1))
    simp only [norm_neg] at h2
    calc
      _ ≤ ‖kernel (2 * x.2)‖ + ‖kernel (x.2 - x.1)‖ + ‖kernel (x.2 + x.1)‖ := by linarith
      _ ≤ 1 / η + 1 / η + 1 / η := add_le_add (add_le_add (hk h2w) (hk hwm)) (hk hwp)
      _ = _ := by ring
  exact norm_prod_le_iff.mpr ⟨hpositive, hnegative⟩

/-- A collision-free limiting state gives a genuine collision-free right extension. -/
theorem exists_right_extension_of_tendsto {u : ℝ → VortexState} {a b : ℝ} {x : VortexState}
    (hab : a < b)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hufree : ∀ t ∈ Ioo a b, u t ∈ collisionFree)
    (hulim : Tendsto u (𝓝[<] b) (𝓝 x)) (hx : x ∈ collisionFree) :
    ∃ c > b, ∃ v : ℝ → VortexState,
      (∀ t ∈ Ioo a b, v t = u t) ∧ v b = x ∧
        ∀ t ∈ Ioo a c, v t ∈ collisionFree ∧ HasDerivAt v (isolatedField (v t)) t := by
  obtain ⟨localCurve, hlocal_b, ε, hε, hlocal⟩ := isolatedField_exists_local_solution hx b
  obtain ⟨c, hbc, v, hagree, hv⟩ :=
    PDE.Analysis.Evolution.exists_right_extension_of_tendsto_of_local hab hu hulim
      (isolatedField_contDiffAt hx).continuousAt hε hlocal_b (fun t ht => (hlocal t ht).2)
  have hvb := hv b ⟨hab, hbc⟩
  have hvlim : Tendsto v (𝓝[<] b) (𝓝 x) := by
    apply hulim.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hagree t ht).symm
  have hvlim' : Tendsto v (𝓝[<] b) (𝓝 (v b)) :=
    hvb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hvbx : v b = x := tendsto_nhds_unique hvlim' hvlim
  have hpreimage : {t : ℝ | v t ∈ collisionFree} ∈ 𝓝 b :=
    hvb.continuousAt (collisionFree_isOpen.mem_nhds (by rw [hvbx]; exact hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpreimage
  refine ⟨min c (b + δ / 2), lt_min hbc (by linarith), v, hagree, hvbx, ?_⟩
  intro t ht
  have htc : t ∈ Ioo a c := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  refine ⟨?_, hv t htc⟩
  by_cases htb : t < b
  · rw [hagree t ⟨ht.1, htb⟩]
    exact hufree t ⟨ht.1, htb⟩
  · have hdist : dist t b < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt htb))]
      have := min_le_right c (b + δ / 2)
      linarith [ht.2]
    exact hball hdist

/-- A uniform positive clearance survives passage to a finite endpoint limit. -/
theorem clearance_le_of_tendsto {u : ℝ → VortexState} {a b η : ℝ} {x : VortexState}
    (hab : a < b) (hulim : Tendsto u (𝓝[<] b) (𝓝 x))
    (hsep : ∀ t ∈ Ioo a b, η ≤ clearance (u t)) : η ≤ clearance x := by
  apply ge_of_tendsto (clearance_continuous.continuousAt.tendsto.comp hulim)
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact hsep t ht

/-- The Cauchy criterion uses local smoothness only after noncollision at the limit is proved. -/
theorem exists_right_extension_of_cauchy {u : ℝ → VortexState} {a b η : ℝ}
    (hab : a < b) (hη : 0 < η)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hsep : ∀ t ∈ Ioo a b, η ≤ clearance (u t))
    (huc : Cauchy (map u (𝓝[<] b))) :
    ∃ c > b, ∃ v : ℝ → VortexState,
      (∀ t ∈ Ioo a b, v t = u t) ∧
        ∀ t ∈ Ioo a c, v t ∈ collisionFree ∧ HasDerivAt v (isolatedField (v t)) t := by
  obtain ⟨x, hulim⟩ := cauchy_map_iff_exists_tendsto.mp huc
  have hx : x ∈ collisionFree := (clearance_pos_iff x).mp
    (hη.trans_le (clearance_le_of_tendsto hab hulim hsep))
  have hufree : ∀ t ∈ Ioo a b, u t ∈ collisionFree :=
    fun t ht => (clearance_pos_iff (u t)).mp (hη.trans_le (hsep t ht))
  obtain ⟨c, hbc, v, hagree, hvb, hv⟩ := exists_right_extension_of_tendsto hab hu hufree hulim hx
  exact ⟨c, hbc, v, hagree, hv⟩

/-- A velocity bound on the actual trajectory makes its finite-endpoint filter Cauchy. -/
theorem cauchy_map_of_bounded_velocity {u : ℝ → VortexState} {a b : ℝ} {M : ℝ≥0}
    (hab : a < b)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hbound : ∀ t ∈ Ioo a b, ‖isolatedField (u t)‖ ≤ M) :
    Cauchy (map u (𝓝[<] b)) := by
  have hLip : LipschitzOnWith M u (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hu t ht).hasDerivWithinAt) (fun t ht => by exact_mod_cast hbound t ht)
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  have hd := (ht.comp tendsto_fst).dist (ht.comp tendsto_snd)
  have hzero : Tendsto (fun p : ℝ × ℝ => (M : ℝ) * dist p.1 p.2)
      ((𝓝[<] b) ×ˢ (𝓝[<] b)) (𝓝 0) := by
    simpa only [Function.comp_def, dist_self, mul_zero] using hd.const_mul (M : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hzero
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT hab) (Ioo_mem_nhdsLT hab)] with p hp
  exact hLip.dist_le_mul p.1 hp.1 p.2 hp.2

/-- Uniform separation alone prevents a finite endpoint of this isolated vortex ODE.
The proof derives the velocity bound and endpoint limit; it does not assume global C¹. -/
theorem exists_right_extension_of_uniform_noncollision {u : ℝ → VortexState} {a b η : ℝ}
    (hab : a < b) (hη : 0 < η)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hsep : ∀ t ∈ Ioo a b, η ≤ clearance (u t)) :
    ∃ c > b, ∃ v : ℝ → VortexState,
      (∀ t ∈ Ioo a b, v t = u t) ∧
        ∀ t ∈ Ioo a c, v t ∈ collisionFree ∧ HasDerivAt v (isolatedField (v t)) t := by
  let M : ℝ≥0 := ⟨3 / η, (div_pos (by norm_num) hη).le⟩
  have hbound : ∀ t ∈ Ioo a b, ‖isolatedField (u t)‖ ≤ M :=
    fun t ht => isolatedField_norm_le hη (hsep t ht)
  exact exists_right_extension_of_cauchy hab hη hu hsep
    (cauchy_map_of_bounded_velocity hab hu hbound)

/-- The proved source branch separation gives an explicit uniform collision clearance. -/
theorem clearance_on_positive_branch {x : VortexState} (hx : x ∈ collisionFree)
    (hA : Intrinsic.A x.1 x.2 = 1) (hV : ActualSaddle.V x.1 x.2 = 0)
    (hU : 0 < ActualSaddle.U x.1 x.2) : (1 / 4 : ℝ) ≤ clearance x := by
  have hsep := Outgoing.branch_separation hx.1 hx.2.1 hA hV hU
  have hsqrt : (9 / 8 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [clearance, le_min_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg x.1)).mp
    nlinarith [hsep.2.2.2]
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg x.2)).mp
    nlinarith [hsep.2.2.1]
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg (x.1 - x.2))).mp
    linarith [hsep.1]
  · apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg (x.1 + x.2))).mp
    linarith [hsep.2.1]

/-- Any actual branch trajectory on a finite open interval extends past its right endpoint.
Constructing a maximal trajectory and proving its branch invariance are separate obligations. -/
theorem exists_right_extension_on_positive_branch {u : ℝ → VortexState} {a b : ℝ}
    (hab : a < b)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (isolatedField (u t)) t)
    (hbranch : ∀ t ∈ Ioo a b, u t ∈ collisionFree ∧
      Intrinsic.A (u t).1 (u t).2 = 1 ∧ ActualSaddle.V (u t).1 (u t).2 = 0 ∧
        0 < ActualSaddle.U (u t).1 (u t).2) :
    ∃ c > b, ∃ v : ℝ → VortexState,
      (∀ t ∈ Ioo a b, v t = u t) ∧
        ∀ t ∈ Ioo a c, v t ∈ collisionFree ∧ HasDerivAt v (isolatedField (v t)) t := by
  apply exists_right_extension_of_uniform_noncollision hab (by norm_num : (0 : ℝ) < 1 / 4) hu
  intro t ht
  obtain ⟨hfree, hA, hV, hU⟩ := hbranch t ht
  exact clearance_on_positive_branch hfree hA hV hU

end EulerLean.Vortex.OutgoingContinuation
