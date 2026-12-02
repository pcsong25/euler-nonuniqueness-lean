import EulerLean.Euler.CanonicalGlobalSmallExponent
import EulerLean.Euler.WeightedLpInterpolation

/-! Strong global Lsigma continuity from the original strong
L1/Lp vorticity path, for EVERY finite real p>1. The fixed internal
a=min(p,3/2), sigma=a+1>2 are chosen before all physical times. Genuine
AE-integrable canonical rows precede the difference identity and finite
Young bound. No support, desired velocity path, flow or PDE certificate.
Source: pinned Definition1.1/PDF3 canonical kernel; no momentum claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalGlobalLpContinuity
open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem small_exponent_path {a : ℝ} (ha : 1<a) (ha2 : a<2)
    {ω : ℝ→Plane→ℝ}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (haω : StrongLpPath ω (ENNReal.ofReal a) (one_le_ofReal_of_one_lt ha) volume) :
    StrongLpPath (fun t=>canonicalVelocity (ω t)) (ENNReal.ofReal (a+1))
      (one_le_ofReal_of_one_lt (ha.trans (lt_add_one a))) volume := by
  let : Fact (1≤ENNReal.ofReal (a+1)) :=
    ⟨one_le_ofReal_of_one_lt (ha.trans (lt_add_one a))⟩
  let b:=a*(a+1)/(a*(a+1)-1)
  let near:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
  let far:Plane→Plane:=(Metric.ball (0:Plane) 1)ᶜ.indicator kernel
  have hm (t:Icc (0:ℝ) 1) :
      MemLp (canonicalVelocity (ω t)) (ENNReal.ofReal (a+1)) volume :=
    (CanonicalGlobalSmallExponent.bound ha ha2 (h1.memLp t t.2)
      (haω.memLp t t.2)).2.2.2.1
  refine ⟨fun t ht=>hm ⟨t,ht⟩,?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s:Icc (0:ℝ) 1=>(hm s).toLp (canonicalVelocity (ω s)))
    (𝓝 t) (𝓝 ((hm t).toLp (canonicalVelocity (ω t))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (s:Icc (0:ℝ) 1) :
      ‖(hm s).toLp (canonicalVelocity (ω s))-(hm t).toLp (canonicalVelocity (ω t))‖ ≤
        (eLpNorm near (ENNReal.ofReal b) volume).toReal *
          (eLpNorm (fun x=>ω s x-ω t x) (ENNReal.ofReal a) volume).toReal +
        (eLpNorm far (ENNReal.ofReal (a+1)) volume).toReal *
          (eLpNorm (fun x=>ω s x-ω t x) 1 volume).toReal := by
    have hs1:MemLp (fun x=>ω s x-ω t x) 1 volume:=
      (h1.memLp s s.2).sub (h1.memLp t t.2)
    have hsa:MemLp (fun x=>ω s x-ω t x) (ENNReal.ofReal a) volume:=
      (haω.memLp s s.2).sub (haω.memLp t t.2)
    have hEq := CanonicalAEIntegrability.canonicalVelocity_sub
      (h1.memLp s s.2) (h1.memLp t t.2)
    rw [←MemLp.toLp_sub,Lp.norm_toLp]
    simp only [Pi.sub_def]
    rw [←eLpNorm_congr_ae hEq]
    exact (CanonicalGlobalSmallExponent.bound ha ha2 hs1 hsa).2.2.2.2.2
  have hsmall:=((haω.tendsto_eLpNorm_sub_toReal t).const_mul
      (eLpNorm near (ENNReal.ofReal b) volume).toReal).add
    ((h1.tendsto_eLpNorm_sub_toReal t).const_mul
      (eLpNorm far (ENNReal.ofReal (a+1)) volume).toReal)
  simp only [mul_zero,add_zero] at hsmall
  exact squeeze_zero (fun _=>norm_nonneg _) hbound hsmall

theorem strongLpPath {p : ℝ} (hp : 1<p)
    {ω : ℝ→Plane→ℝ} {u : ℝ→Plane→Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpω : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u) :
    let a:=min p (3/2:ℝ)
    let σ:=a+1
    let hσ:1<σ:=(lt_min hp (by norm_num : (1:ℝ)<3/2)).trans (lt_add_one a)
    StrongLpPath u (ENNReal.ofReal σ) (one_le_ofReal_of_one_lt hσ) volume := by
  let a:=min p (3/2:ℝ)
  have ha:1<a:=lt_min hp (by norm_num)
  have ha2:a<2:=lt_of_le_of_lt (min_le_right p (3/2:ℝ)) (by norm_num)
  have haω:StrongLpPath ω (ENNReal.ofReal a) (one_le_ofReal_of_one_lt ha) volume:=
    StrongLpPath.interpolate_one ha (min_le_left p (3/2:ℝ)) h1 hpω
  apply (small_exponent_path ha ha2 h1 haω).congr_ae
  intro t ht
  filter_upwards [hcanonical t ht] with x hx
  exact hx.2.symm

end EulerLean.Euler.CanonicalGlobalLpContinuity
