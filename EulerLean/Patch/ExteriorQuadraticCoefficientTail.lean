/-
Genuine quadratic exterior Taylor tail, source PDF85/88 and (3.19).
The actual normalized antiholomorphic coefficients have factor eta^(n+1).
After removing the affine modes, the actual Cauchy estimate gives a
summable geometric majorant for n>=2 and
sum 2^n*|c_n|<=8*A*eta^3/R. Summability precedes the quantitative sum.
This is the extra spatial eta needed after dividing the literal core
mean by eta. No averaging, transport or dynamic comparison is assumed.
-/
import EulerLean.Patch.RadialExteriorCentering

noncomputable section
namespace EulerLean.Patch.ExteriorQuadraticCoefficientTail
open Set Metric Euler ExteriorTaylorCoefficients

theorem normalized_quadratic_sum {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane}
    (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:closedBall b R⊆S)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    Summable (fun n:ℕ=>(2:ℝ)^(n+2)*‖normalizedCoefficient η V b (n+2)‖) ∧
    (∑'n:ℕ,(2:ℝ)^(n+2)*‖normalizedCoefficient η V b (n+2)‖)≤8*A*η^3/R := by
  have hA0:0≤A:=(norm_nonneg (coefficient V b 1)).trans (by
    simpa only [Nat.zero_add,Nat.cast_zero,zero_add,one_mul,pow_zero,div_one] using
      coefficient_bound hS hV hdiv hcurl hR hball hA 0)
  have hdrop (n:ℕ):‖coefficient V b (n+2)‖≤A/R^(n+1):=by
    have hh:=coefficient_bound hS hV hdiv hcurl hR hball hA (n+1)
    have hfac:(1:ℝ)≤(n+1:ℝ)+1:=by have hn:0≤(n:ℝ):=Nat.cast_nonneg n; linarith only [hn]
    have hnorm:‖coefficient V b (n+2)‖≤((n+1:ℝ)+1)*‖coefficient V b (n+2)‖:=
      le_mul_of_one_le_left (norm_nonneg _) hfac
    exact hnorm.trans (by simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_one] using hh)
  have hr0:0≤2*η/R:=div_nonneg (by positivity) hR.le
  have hr:2*η/R≤1/2:=(div_le_iff₀ hR).mpr (by linarith only [hηR])
  have hpoint (n:ℕ):(2:ℝ)^(n+2)*‖normalizedCoefficient η V b (n+2)‖≤
      (4*A*η^3/R)*(1/2:ℝ)^n:=by
    rw [normalizedCoefficient,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη.le]
    calc
      _ ≤ (2:ℝ)^(n+2)*(η^(n+2+1)*(A/R^(n+1))):=by gcongr; exact hdrop n
      _ = (4*A*η^3/R)*(2*η/R)^n:=by
        simp only [mul_pow,pow_succ,div_eq_mul_inv]
        ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) (by positivity)
  have hgeo:Summable (fun n:ℕ=>(1/2:ℝ)^n):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs:Summable (fun n:ℕ=>(2:ℝ)^(n+2)*‖normalizedCoefficient η V b (n+2)‖):=
    (hgeo.mul_left (4*A*η^3/R)).of_nonneg_of_le (fun n=>by positivity) hpoint
  refine ⟨hs,(Summable.tsum_le_tsum hpoint hs (hgeo.mul_left _)).trans_eq ?_⟩
  rw [hgeo.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

end EulerLean.Patch.ExteriorQuadraticCoefficientTail
