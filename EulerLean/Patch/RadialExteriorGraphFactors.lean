/-
Actual factors in the same-field graph difference, source PDF85--86.
Convolution powers of the two actual radii are subtracted before their
weighted norm estimate. The literal moment difference is derived through
its genuine Fourier integral and the real-power mean-value bound. Both
weighted coefficient rows are summable before every shift and subtraction.
The resulting mean-subtracted monomial difference has growth
8*(n+2)^2*(3/2)^n times the first-order graph difference. The original
monomial factor is bounded by2*(n+2)*(3/2)^n. Only the two first-order
smallness bounds are assumed. No assigned moment, normal-operator
Lipschitz estimate, time evolution or PDE statement is used.
-/
import EulerLean.Patch.RadialExteriorSeriesChange

noncomputable section
namespace EulerLean.Patch.RadialExteriorGraphFactors
open Set Filter MeasureTheory Euler CircularMultiplier WienerLogSeries WienerLogDifference
open WienerConvolution WienerProjections WienerNormalRemainder RadialExteriorMonomial
open RadialExteriorMonomialBounds RadialMonomialMean RadialExteriorOperator FourierReconstruction
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

theorem radius_power_difference {ρ:ℝ} (hρ:0≤ρ) {f g:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hg:Summable (fun m=>weight ρ 1 m*‖g m‖))
    (hfs:wienerNorm ρ 1 f≤1/16) (hgs:wienerNorm ρ 1 g≤1/16) (n:ℕ):
    Summable (fun m=>weight ρ 1 m*‖(coefficientPower (radiusCoefficients f) n-coefficientPower (radiusCoefficients g) n) m‖) ∧
    wienerNorm ρ 1 (coefficientPower (radiusCoefficients f) n-coefficientPower (radiusCoefficients g) n)≤
      (n:ℝ)*(17/16:ℝ)^n*wienerNorm ρ 1 (f-g) := by
  have hD:=wienerNorm_nonneg ρ 1 (f-g)
  have he:radiusCoefficients f-radiusCoefficients g=f-g:=by
    funext m
    simp only [radiusCoefficients,Pi.sub_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  cases n with
  | zero => simp only [coefficientPower,sub_self,Pi.zero_apply,norm_zero,mul_zero,summable_zero,
      wienerNorm,tsum_zero,Nat.cast_zero,pow_zero,zero_mul,le_refl,and_self]
  | succ n =>
    cases n with
    | zero =>
      rw [coefficientPower_one,coefficientPower_one,he]
      refine ⟨weighted_sub _ (fun m=>(weight_pos ρ 1 m).le) _ _ hf hg,?_⟩
      norm_num only [Nat.reduceAdd,Nat.cast_one,pow_one,one_mul]
      linarith only [hD]
    | succ k =>
      have hp (a b:ℤ):weight ρ 1 (a+b)≤weight ρ 1 a*weight ρ 1 b+weight ρ 1 a*weight ρ 1 b:=
        (weight_submultiplicative hρ 1 a b).trans (le_add_of_nonneg_right
          (mul_nonneg (weight_pos ρ 1 a).le (weight_pos ρ 1 b).le))
      have hF:wienerNorm ρ 1 (radiusCoefficients f)≤17/16:=by linarith only [radius_bound hf,hfs]
      have hG:wienerNorm ρ 1 (radiusCoefficients g)≤17/16:=by linarith only [radius_bound hg,hgs]
      have hh:=power_difference_bounds (weight ρ 1) (weight ρ 1) (one_le_weight hρ 1) (fun _=>le_rfl)
        (weight_submultiplicative hρ 1) hp _ _ (weighted_radius hf) (weighted_radius hg) hF hG hF hG k
      have hb:wienerNorm ρ 1 (coefficientPower (radiusCoefficients f) (k+2)-coefficientPower (radiusCoefficients g) (k+2))≤
          (k+2:ℝ)*(17/16:ℝ)^(k+1)*wienerNorm ρ 1 (f-g):=by
        simpa only [he,coefficientNorm,wienerNorm] using hh.2.2.1
      have hPow:(17/16:ℝ)^(k+1)≤(17/16:ℝ)^(k+2):=by
        rw [show k+2=k+1+1 by omega,pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by norm_num)
      refine ⟨hh.1,?_⟩
      have hBound:=hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (by positivity : (0:ℝ)≤k+2)) hD)
      convert! hBound using 1; push_cast; ring

theorem moment_difference_weighted {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f g:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hg:Summable (fun m=>weight ρ 1 m*‖g m‖))
    (hfr:∀m,f (-m)=star (f m)) (hgr:∀m,g (-m)=star (g m))
    (hfs:(∑'m,‖f m‖)<1) (hgs:(∑'m,‖g m‖)<1)
    (hfsmall:wienerNorm ρ 1 f≤1/16) (hgsmall:wienerNorm ρ 1 g≤1/16) (n:ℕ):
    ‖momentCoefficient f n-momentCoefficient g n‖*weight ρ 1 (-1)≤
      6*(3/2:ℝ)^n*wienerNorm ρ 1 (f-g) := by
  have hfp:=(CircularLogSeriesVelocity.summability_of_weighted hρ0 hf).1
  have hgp:=(CircularLogSeriesVelocity.summability_of_weighted hρ0 hg).1
  have hD:=weighted_sub (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hf hg
  have hD0:=wienerNorm_nonneg ρ 1 (f-g)
  have hR (v:ℤ→ℂ) (hv:Summable (fun m=>weight ρ 1 m*‖v m‖))
      (hvs:wienerNorm ρ 1 v≤1/16) (θ:𝕋):radius v θ≤17/16:=by
    have hh:=(Complex.re_le_norm _).trans (RadialNormalGraphLipschitz.norm_reconstruct_le hρ0 hv θ)
    change 1+(reconstruct v θ).re≤_
    linarith only [hh,hvs]
  have hDiff (θ:𝕋):|radius f θ-radius g θ|≤wienerNorm ρ 1 (f-g):=by
    have hh:=RadialNormalGraphLipschitz.norm_reconstruct_le hρ0 hD θ
    rw [WienerTimeFourierLimit.reconstruct_sub hfp hgp,ContinuousMap.sub_apply] at hh
    have hr:=Complex.abs_re_le_norm (reconstruct f θ-reconstruct g θ)
    simp only [radius,ContinuousMap.coe_mk,add_sub_add_left_eq_sub]
    exact hr.trans hh
  have hm:=RadialExteriorMomentSmall.moment_difference_radius hfp hgp hfr hgr hfs hgs hD0
    (hR f hf hfsmall) (hR g hg hgsmall) hDiff n
  have he:=exponential_quarter hρ
  have hPower:(17/16:ℝ)^n≤(3/2:ℝ)^n:=pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hw:weight ρ 1 (-1)=2*Real.exp ρ:=by norm_num [weight]
  calc
    _ ≤ (2*wienerNorm ρ 1 (f-g)*(17/16:ℝ)^(n+1))*(2*Real.exp ρ):=by
      rw [hw]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (4*(17/16:ℝ)*Real.exp ρ)*wienerNorm ρ 1 (f-g)*(17/16:ℝ)^n:=by rw [pow_succ]; ring
    _ ≤ 6*wienerNorm ρ 1 (f-g)*(3/2:ℝ)^n:=by
      have hc:4*(17/16:ℝ)*Real.exp ρ≤6:=by nlinarith only [he]
      gcongr
    _ = _:=by ring

theorem difference_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f g:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hg:Summable (fun m=>weight ρ 1 m*‖g m‖))
    (hfr:∀m,f (-m)=star (f m)) (hgr:∀m,g (-m)=star (g m))
    (hfs:(∑'m,‖f m‖)<1) (hgs:(∑'m,‖g m‖)<1)
    (hfsmall:wienerNorm ρ 1 f≤1/16) (hgsmall:wienerNorm ρ 1 g≤1/16) (n:ℕ):
    Summable (fun m=>weight ρ 1 m*‖(difference f n-difference g n) m‖) ∧
    wienerNorm ρ 1 (difference f n-difference g n)≤
      8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 (f-g) := by
  have he:difference f n-difference g n=
      WienerRadialProjection.shift (-(n:ℤ)-1)
        (coefficientPower (radiusCoefficients f) n-coefficientPower (radiusCoefficients g) n)-
        (momentCoefficient f n-momentCoefficient g n) • Pi.single (-1) 1:=by
    rw [←WienerTangentialProjection.shift_sub,sub_smul]
    funext m
    simp only [difference,Pi.sub_apply]
    ring
  rw [he]
  have hp:=radius_power_difference hρ0 hf hg hfsmall hgsmall n
  have hshift:=WienerRadialProjection.shift_weighted hρ0 1 (-(n:ℤ)-1) hp.1
  have hδ:=WienerRadialProjection.single_weighted ρ 1 (-1)
  have hsub:=sub_bound hshift.1 (weighted_smul hδ.1 (momentCoefficient f n-momentCoefficient g n))
  have hD:=wienerNorm_nonneg ρ 1 (f-g)
  have hSh:=shifted_power_bound hρ (E:=1/16) (by norm_num) (by norm_num) n
  norm_num only [show (1:ℝ)+1/16=17/16 by norm_num] at hSh
  have hMom:=moment_difference_weighted hρ0 hρ hf hg hfr hgr hfs hgs hfsmall hgsmall n
  have hnorm:wienerNorm ρ 1 ((momentCoefficient f n-momentCoefficient g n) • Pi.single (-1) 1)=
      ‖momentCoefficient f n-momentCoefficient g n‖*weight ρ 1 (-1):=by rw [smul_norm,hδ.2]
  refine ⟨hsub.1,?_⟩
  calc
    _ ≤ weight ρ 1 (-(n:ℤ)-1)*((n:ℝ)*(17/16:ℝ)^n*wienerNorm ρ 1 (f-g))+
        ‖momentCoefficient f n-momentCoefficient g n‖*weight ρ 1 (-1):=by
      exact hsub.2.trans (add_le_add (hshift.2.trans
        (mul_le_mul_of_nonneg_left hp.2 (weight_pos _ _ _).le)) hnorm.le)
    _ = ((n:ℝ)*wienerNorm ρ 1 (f-g))*(weight ρ 1 (-(n:ℤ)-1)*(17/16:ℝ)^n)+
        ‖momentCoefficient f n-momentCoefficient g n‖*weight ρ 1 (-1):=by ring
    _ ≤ ((n:ℝ)*wienerNorm ρ 1 (f-g))*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n)+
        6*(3/2:ℝ)^n*wienerNorm ρ 1 (f-g):=by gcongr
    _ ≤ _:=by
      have hN:0≤(n:ℝ):=Nat.cast_nonneg n
      have hC:(n:ℝ)*((n:ℝ)+2)*(4/3)+6≤8*((n:ℝ)+2)^2:=by nlinarith [sq_nonneg (n:ℝ)]
      have hh:=mul_le_mul_of_nonneg_right hC (by positivity : 0≤(3/2:ℝ)^n*wienerNorm ρ 1 (f-g))
      nlinarith only [hh]

theorem difference_size {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hfr:∀m,f (-m)=star (f m))
    (hs:(∑'m,‖f m‖)<1) (hsmall:wienerNorm ρ 1 f≤1/16) {n:ℕ} (hn:0<n):
    wienerNorm ρ 1 (difference f n)≤2*((n:ℝ)+2)*(3/2:ℝ)^n := by
  have hShift:=shifted_power_bound hρ (wienerNorm_nonneg ρ 1 f) hsmall n
  have hMom:=RadialExteriorMomentSmall.moment_weighted_bound hρ0 hρ hf hfr hs hsmall hn
  have hN:0≤(n:ℝ):=Nat.cast_nonneg n
  have hEs:=mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤6*(3/2:ℝ)^n)
  have hb:=(difference_bound hρ0 hf n).trans (add_le_add hShift hMom)
  have hP:0≤(3/2:ℝ)^n:=by positivity
  nlinarith only [hb,hEs,hP,mul_nonneg hN hP]

end EulerLean.Patch.RadialExteriorGraphFactors
