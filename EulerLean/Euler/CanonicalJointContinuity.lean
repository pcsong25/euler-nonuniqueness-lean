import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.OsgoodUniqueness

/-!
# Joint continuity of the actual bounded-vorticity canonical field

The same actual vorticity representative has strong `L¹` and `L³` paths.
Strong convergence gives uniform spatial convergence of the actual canonical
convolution in time; the proved Osgood modulus gives spatial continuity.
The conclusion is joint continuity through both physical endpoints. No velocity
continuity, trajectory, flow, or Euler existence is assumed.
-/

namespace EulerLean.Euler

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The actual canonical convolution is spatially continuous for `L¹ ∩ L∞`
data. Continuity at the pole comes from the proved Osgood modulus, whose
value at zero is obtained from the actual continuous function `r log r`. -/
theorem continuous_canonicalVelocity_of_memLp_one_top
    {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) :
    Continuous (canonicalVelocity ω) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdist : Tendsto (fun y : Plane ↦ ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : Plane ↦ ‖y - x‖) := by fun_prop
    simpa only [sub_self, norm_zero] using hc.tendsto x
  have hsmall := ((Osgood.continuous_osgoodModulus (by norm_num : (0 : ℝ) < 1)).continuousAt.tendsto.comp hdist).const_mul
    ((28 * Real.pi + 8) * ((eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal))
  simp only [Osgood.osgoodModulus_zero, mul_zero] at hsmall
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hsmall
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  apply Osgood.canonicalVelocity_sub_le_osgood h1 hTop le_rfl (by norm_num) y x
  have hy' : dist y x < 1 := hy
  exact (by simpa only [dist_eq_norm] using hy'.le)

/-- Strong continuity of the two actual vorticity classes gives uniform
convergence of the entire canonical field at every physical time. -/
theorem tendstoUniformly_canonicalVelocity_of_strongLpPaths
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume) (t : Icc (0 : ℝ) 1) :
    TendstoUniformly (fun s : Icc (0 : ℝ) 1 ↦ canonicalVelocity (ω s))
      (canonicalVelocity (ω t)) (𝓝 t) := by
  apply tendstoUniformly_canonicalVelocity_of_strong_vorticity
    (ι := Icc (0 : ℝ) 1) (ω := fun s : Icc (0 : ℝ) 1 ↦ ω s) (q := 3) (by norm_num)
    (fun s ↦ h1.memLp s s.2)
    (fun s ↦ by simpa using h3.memLp s s.2)
    (h1.memLp t t.2) (by simpa using h3.memLp t t.2)
    (h1.tendsto_eLpNorm_sub_toReal t)
  simpa using h3.tendsto_eLpNorm_sub_toReal t

/-- Genuine joint continuity on the closed-time product. The `L∞` hypotheses
are per-time membership; no uniform essential-supremum bound is needed for
this continuity conclusion. -/
theorem continuous_canonicalVelocity_joint_closedTime
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) :
    Continuous (fun p : Icc (0 : ℝ) 1 × Plane ↦ canonicalVelocity (ω p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htime := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_canonicalVelocity_of_strongLpPaths h1 h3 p.1)) (ε / 2) (half_pos hε)
  have htime' := (continuous_fst.tendsto p).eventually htime
  have hspace : Tendsto (fun q : Icc (0 : ℝ) 1 × Plane ↦ canonicalVelocity (ω p.1) q.2)
      (𝓝 p) (𝓝 (canonicalVelocity (ω p.1) p.2)) :=
    (continuous_canonicalVelocity_of_memLp_one_top (h1.memLp p.1 p.1.2)
      (hTop p.1 p.1.2)).continuousAt.tendsto.comp (continuous_snd.tendsto p)
  filter_upwards [htime', (Metric.tendsto_nhds.mp hspace) (ε / 2) (half_pos hε)] with q hqt hqx
  apply (dist_triangle _ (canonicalVelocity (ω p.1) q.2) _).trans_lt
  have hqtime : dist (canonicalVelocity (ω q.1) q.2) (canonicalVelocity (ω p.1) q.2) < ε / 2 := by
    rw [dist_comm]
    exact hqt q.2
  linarith

/-- The actual canonical field is jointly continuous on the ambient physical
slab, in the precise form used by the finite-interval Osgood construction. -/
theorem continuousOn_canonicalVelocity_spacetime
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) :
    ContinuousOn (fun p : ℝ × Plane ↦ canonicalVelocity (ω p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hT : (0 : ℝ) ≤ 1 := by norm_num
  have hglobal : Continuous (fun p : ℝ × Plane ↦
      canonicalVelocity (ω (projIcc 0 1 hT p.1)) p.2) :=
    (continuous_canonicalVelocity_joint_closedTime h1 h3 hTop).comp
      (((continuous_projIcc (h := hT)).comp continuous_fst).prodMk continuous_snd)
  apply hglobal.continuousOn.congr
  intro p hp
  simp only [projIcc_of_mem hT hp.1]

end EulerLean.Euler
