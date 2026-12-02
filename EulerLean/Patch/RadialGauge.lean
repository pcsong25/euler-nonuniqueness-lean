import EulerLean.Patch.RadialDomain

/-!
# The actual continuous gauge of a positive periodic radial domain

The gauge is literally norm(z)/R(arg(z)), with the angle taken modulo
2pi. A genuine uniform positive radius bound controls the gauge at the
origin; the angle itself is never claimed continuous there. Away from
zero the primary complex argument into Real.Angle is continuous, including
across the real-argument branch cut. These two arguments prove actual
joint continuity in any topological profile parameter and the point.

The strict unit sublevel is the literal RadialDomain.domain. Its unit
level set is exactly the FULL original radial contour range, proved by
actual polar reconstruction, with neither a Jordan theorem nor a supplied
boundary characterization. No flow, contour PDE or transport is assumed.
-/

noncomputable section
namespace EulerLean.Patch.RadialGauge
open Set Filter Euler
open scoped Topology

def gauge {A : Type*} (R : A → Real.Angle → ℝ) (a : A) (z : Plane) : ℝ :=
  ‖z‖ / R a (Complex.arg z)

lemma gauge_zero {A : Type*} (R : A → Real.Angle → ℝ) (a : A) : gauge R a 0 = 0 := by
  simp only [gauge,norm_zero,zero_div]

lemma nonneg {A : Type*} {R : A → Real.Angle → ℝ} {m : ℝ} (hm : 0 < m)
    (hR : ∀ a θ, m ≤ R a θ) (a : A) (z : Plane) : 0 ≤ gauge R a z :=
  div_nonneg (norm_nonneg _) (hm.le.trans (hR _ _))

lemma le_norm_div {A : Type*} {R : A → Real.Angle → ℝ} {m : ℝ} (hm : 0 < m)
    (hR : ∀ a θ, m ≤ R a θ) (a : A) (z : Plane) : gauge R a z ≤ ‖z‖ / m :=
  div_le_div_of_nonneg_left (norm_nonneg _) hm (hR _ _)

theorem continuous {A : Type*} [TopologicalSpace A] {R : A → Real.Angle → ℝ}
    (hR : Continuous (Function.uncurry R)) {m : ℝ} (hm : 0 < m)
    (hLower : ∀ a θ, m ≤ R a θ) : Continuous (Function.uncurry (gauge R)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2 = 0
  · change Tendsto (Function.uncurry (gauge R)) (𝓝 p) (𝓝 (gauge R p.1 p.2))
    rw [hp,gauge_zero]
    have ht : Tendsto (fun q : A × Plane ↦ ‖q.2‖/m) (𝓝 p) (𝓝 0) := by
      simpa only [hp,norm_zero,zero_div] using (continuous_snd.norm.div_const m).tendsto p
    exact squeeze_zero' (Eventually.of_forall (fun q ↦ nonneg hm hLower q.1 q.2))
      (Eventually.of_forall (fun q ↦ le_norm_div hm hLower q.1 q.2)) ht
  · have ha : ContinuousAt (fun q : A × Plane ↦ (Complex.arg q.2 : Real.Angle)) p :=
      (Complex.continuousAt_arg_coe_angle hp).comp continuousAt_snd
    exact continuous_snd.norm.continuousAt.div
      (hR.continuousAt.comp (continuousAt_fst.prodMk ha)) (ne_of_gt (hm.trans_le (hLower _ _)))

theorem lt_one_iff_mem_domain {A : Type*} {R : A → Real.Angle → ℝ}
    (hR : ∀ a θ, 0 < R a θ) (a : A) (z : Plane) :
    gauge R a z < 1 ↔ z ∈ RadialDomain.domain (fun θ ↦ R a θ) :=
  div_lt_one (hR _ _)

theorem eq_one_iff {A : Type*} {R : A → Real.Angle → ℝ}
    (hR : ∀ a θ, 0 < R a θ) (a : A) (z : Plane) :
    gauge R a z = 1 ↔ ‖z‖ = R a (Complex.arg z) :=
  div_eq_one_iff_eq (hR _ _).ne'

theorem arg_contour {A : Type*} {R : A → Real.Angle → ℝ}
    (hR : ∀ a θ, 0 < R a θ) (a : A) (θ : ℝ) :
    (Complex.arg (RadialDomain.contour (fun θ ↦ R a θ) θ) : Real.Angle) = θ := by
  simpa only [RadialDomain.contour,kernelCircle,Complex.real_smul,Complex.ofReal_one,one_mul,
    Real.Angle.cos_coe,Real.Angle.sin_coe] using
      Complex.arg_mul_cos_add_sin_mul_I_coe_angle (hR a θ) (θ : Real.Angle)

theorem gauge_contour {A : Type*} {R : A → Real.Angle → ℝ}
    (hR : ∀ a θ, 0 < R a θ) (a : A) (θ : ℝ) :
    gauge R a (RadialDomain.contour (fun θ ↦ R a θ) θ) = 1 := by
  rw [eq_one_iff hR,arg_contour hR]
  simp only [RadialDomain.contour,norm_smul,Real.norm_eq_abs,abs_of_pos (hR a θ),
    norm_kernelCircle_eq_abs,abs_one,mul_one]

theorem level_eq_range_contour {A : Type*} {R : A → Real.Angle → ℝ}
    (hR : ∀ a θ, 0 < R a θ) (a : A) :
    {z | gauge R a z = 1} = Set.range (RadialDomain.contour (fun θ ↦ R a θ)) := by
  ext z
  constructor
  · intro hz
    have he := (eq_one_iff hR a z).mp hz
    refine ⟨Complex.arg z, ?_⟩
    rw [RadialDomain.contour,←he]
    simpa only [kernelCircle,Complex.real_smul,Complex.ofReal_one,one_mul,
      Complex.ofReal_cos,Complex.ofReal_sin] using
      Complex.norm_mul_cos_add_sin_mul_I z
  · rintro ⟨θ,rfl⟩
    exact gauge_contour hR a θ

end EulerLean.Patch.RadialGauge
