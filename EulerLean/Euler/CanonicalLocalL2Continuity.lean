import EulerLean.Euler.CanonicalLocalL2SmallExponent
import EulerLean.Euler.WeightedLpInterpolation

/-! Strong local L2 continuity of the SAME canonical velocity for
EVERY finite real p>1. Genuine strong L1/Lp paths are the only vorticity
regularity inputs. The intermediate a=min(p,3/2) is internal; the actual
canonical difference uses honest AE-integrable rows before its norm bound.
Continuity is on the CLOSED physical interval, including both endpoints.
Source: pinned PDF3 Definition1.1/Theorem1.2; no pressure/flow/Euler claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalLocalL2Continuity
open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem small_exponent_path {a : ℝ} (ha : 1<a) (ha2 : a<2)
    {ω : ℝ→Plane→ℝ}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (haω : StrongLpPath ω (ENNReal.ofReal a) (one_le_ofReal_of_one_lt ha) volume) :
    StrongLocalL2Path (fun t=>canonicalVelocity (ω t)) := by
  intro R hR
  let μ:Measure Plane:=(volume:Measure Plane).restrict (Metric.ball 0 R)
  let b:=2*a/(3*a-2)
  let k:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
  have hm (t:Icc (0:ℝ) 1) : MemLp (canonicalVelocity (ω t)) 2 μ :=
    (CanonicalLocalL2SmallExponent.bound ha ha2 (h1.memLp t t.2) (haω.memLp t t.2) R).2.2.1
  refine ⟨fun t ht=>hm ⟨t,ht⟩,?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s:Icc (0:ℝ) 1=>(hm s).toLp (canonicalVelocity (ω s)))
    (𝓝 t) (𝓝 ((hm t).toLp (canonicalVelocity (ω t))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (s:Icc (0:ℝ) 1) :
      ‖(hm s).toLp (canonicalVelocity (ω s))-(hm t).toLp (canonicalVelocity (ω t))‖ ≤
        (eLpNorm k (ENNReal.ofReal b) volume).toReal *
          (eLpNorm (fun x=>ω s x-ω t x) (ENNReal.ofReal a) volume).toReal +
        (eLpNorm (fun x=>ω s x-ω t x) 1 volume).toReal *
          (volume (Metric.ball (0:Plane) R)).toReal^(1/2:ℝ) := by
    have hs1:MemLp (fun x=>ω s x-ω t x) 1 volume:=
      (h1.memLp s s.2).sub (h1.memLp t t.2)
    have hsa:MemLp (fun x=>ω s x-ω t x) (ENNReal.ofReal a) volume:=
      (haω.memLp s s.2).sub (haω.memLp t t.2)
    have hEq : canonicalVelocity (fun x=>ω s x-ω t x) =ᵐ[μ]
        (fun x=>canonicalVelocity (ω s) x-canonicalVelocity (ω t) x):=
      ae_restrict_of_ae (CanonicalAEIntegrability.canonicalVelocity_sub
        (h1.memLp s s.2) (h1.memLp t t.2))
    rw [←MemLp.toLp_sub,Lp.norm_toLp]
    simp only [Pi.sub_def]
    rw [←eLpNorm_congr_ae hEq]
    exact (CanonicalLocalL2SmallExponent.bound ha ha2 hs1 hsa R).2.2.2.2
  have hsmall:=((haω.tendsto_eLpNorm_sub_toReal t).const_mul
      (eLpNorm k (ENNReal.ofReal b) volume).toReal).add
    ((h1.tendsto_eLpNorm_sub_toReal t).mul_const
      ((volume (Metric.ball (0:Plane) R)).toReal^(1/2:ℝ)))
  simp only [mul_zero,zero_mul,add_zero] at hsmall
  exact squeeze_zero (fun _=>norm_nonneg _) hbound hsmall

theorem strongLocalL2Path {p : ℝ} (hp : 1<p)
    {ω : ℝ→Plane→ℝ} {u : ℝ→Plane→Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hpω : StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical : IsCanonicalVelocity ω u) : StrongLocalL2Path u := by
  let a:=min p (3/2:ℝ)
  have ha:1<a:=lt_min hp (by norm_num)
  have ha2:a<2:=lt_of_le_of_lt (min_le_right p (3/2:ℝ)) (by norm_num)
  have haω:StrongLpPath ω (ENNReal.ofReal a) (one_le_ofReal_of_one_lt ha) volume:=
    StrongLpPath.interpolate_one ha (min_le_left p (3/2:ℝ)) h1 hpω
  intro R hR
  apply (small_exponent_path ha ha2 h1 haω R hR).congr_ae
  intro t ht
  apply ae_restrict_of_ae
  filter_upwards [hcanonical t ht] with x hx
  exact hx.2.symm

end EulerLean.Euler.CanonicalLocalL2Continuity
