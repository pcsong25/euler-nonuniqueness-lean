/-
Actual monomial exterior-minus-disk estimates, source PDF85 and (7.17).
The genuine convolution-power difference is compared with the delta sequence.
Positive monomial moments are subtracted from their actual disk values before
estimating the mean term. Weighted summability precedes every subtraction,
shift, product and real projection. The tangent includes the actual angular
derivative, with no smallness assumption on the second-order norm.

For E1<=1/16 and 0<=rho<=1/4 the actual normal-coefficient change is bounded
by 16*(n+2)^2*(3/2)^n*|c|*E2. The SAME physical area chart yields the factor66
in the high-input norm. The strict3/2<2 margin is retained for genuine Cauchy
series summation. No assigned mean, exterior-change, evolution or PDE estimate
is assumed; infinite source summation and the dynamic bounds remain separate.
-/
import EulerLean.Patch.RadialExteriorMomentSmall

noncomputable section
namespace EulerLean.Patch.RadialExteriorMonomialChange
open Set Filter MeasureTheory Euler CircularMultiplier WienerLogSeries WienerLogDifference
open WienerConvolution WienerProjections WienerNormalRemainder RadialExteriorMonomial
open RadialExteriorMonomialBounds RadialMonomialMean
local notation "δ"=>(Pi.single (0:ℤ) (1:ℂ):ℤ→ℂ)

theorem power_unit (n:ℕ):coefficientPower δ n=δ := by
  have he:δ=Set.indicator {0} (fun _=>1):=by
    funext m
    simp only [Pi.single_apply,indicator,mem_singleton_iff]
  induction n with
  | zero => exact he.symm
  | succ n ih =>
    rw [coefficientPower,ih,he]
    exact DiscreteConvolution.addConvolution_indicator_zero_left
      (LinearMap.mul ℂ ℂ) 1 _ (fun y=>one_mul y)

theorem radius_power_change {ρ:ℝ} (hρ:0≤ρ) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (n:ℕ):
    Summable (fun m=>weight ρ 1 m*‖(coefficientPower (radiusCoefficients f) n-δ) m‖) ∧
    wienerNorm ρ 1 (coefficientPower (radiusCoefficients f) n-δ)≤
      (n:ℝ)*(1+wienerNorm ρ 1 f)^n*wienerNorm ρ 1 f := by
  have hE:0≤wienerNorm ρ 1 f:=wienerNorm_nonneg _ _ _
  have hδ:=WienerRadialProjection.single_weighted ρ 1 0
  have hδn:wienerNorm ρ 1 (δ)=1:=by simpa only [weight,Int.cast_zero,abs_zero,
    add_zero,pow_one,mul_zero,Real.exp_zero,mul_one] using hδ.2
  have he:radiusCoefficients f-δ=f:=by
    funext m
    simp only [radiusCoefficients,Pi.sub_apply,Pi.add_apply,add_sub_cancel_left]
  cases n with
  | zero =>
    have hz:coefficientPower (radiusCoefficients f) 0-δ=0:=by rw [←power_unit 0]; simp only [coefficientPower,sub_self]
    simp only [hz,Pi.zero_apply,norm_zero,mul_zero,summable_zero,wienerNorm,tsum_zero,
      Nat.cast_zero,pow_zero,zero_mul,le_refl,and_self]
  | succ n =>
    cases n with
    | zero =>
      rw [coefficientPower_one,he]
      refine ⟨hf,?_⟩
      norm_num only [Nat.reduceAdd,Nat.cast_one,pow_one,one_mul]
      nlinarith only [sq_nonneg (wienerNorm ρ 1 f)]
    | succ k =>
      have hp:∀a b:ℤ,weight ρ 1 (a+b)≤weight ρ 1 a*weight ρ 1 b+weight ρ 1 a*weight ρ 1 b:=
        fun a b=>(weight_submultiplicative hρ 1 a b).trans (le_add_of_nonneg_right (mul_nonneg (weight_pos ρ 1 a).le (weight_pos ρ 1 b).le))
      have hunit:wienerNorm ρ 1 (δ)≤1+wienerNorm ρ 1 f:=by rw [hδn]; linarith only [hE]
      have hh:=power_difference_bounds (weight ρ 1) (weight ρ 1) (one_le_weight hρ 1) (fun _=>le_rfl)
        (weight_submultiplicative hρ 1) hp (radiusCoefficients f) (δ)
        (weighted_radius hf) hδ.1 (radius_bound hf) hunit (radius_bound hf) hunit k
      rw [power_unit] at hh
      have hb:wienerNorm ρ 1 (coefficientPower (radiusCoefficients f) (k+2)-δ)≤
          (k+2:ℝ)*(1+wienerNorm ρ 1 f)^(k+1)*wienerNorm ρ 1 f:=by
        simpa only [he,coefficientNorm,wienerNorm] using hh.2.2.1
      have hPow:(1+wienerNorm ρ 1 f)^(k+1)≤(1+wienerNorm ρ 1 f)^(k+2):=by
        rw [show k+2=k+1+1 by omega,pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith only [hE])
      refine ⟨hh.1,?_⟩
      have hBound:=hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (by positivity : (0:ℝ)≤k+2)) hE)
      convert! hBound using 1; push_cast; ring


theorem difference_disk {n:ℕ} (hn:0<n):
    difference (0:ℤ→ℂ) n=WienerRadialProjection.shift (-(n:ℤ)-1) δ := by
  have hz:radiusCoefficients (0:ℤ→ℂ)=δ:=by simp only [radiusCoefficients,add_zero]
  rw [difference,hz,power_unit,DiskExteriorMean.momentCoefficient_zero,if_neg hn.ne',zero_smul,sub_zero]

theorem difference_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hfr:∀m,f (-m)=star (f m))
    (hs:(∑'m,‖f m‖)<1) (hsmall:wienerNorm ρ 1 f≤1/16) {n:ℕ} (hn:0<n):
    Summable (fun m=>weight ρ 1 m*‖(difference f n-difference 0 n) m‖) ∧
    wienerNorm ρ 1 (difference f n-difference 0 n)≤
      8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 f := by
  have he:difference f n-difference 0 n=
      WienerRadialProjection.shift (-(n:ℤ)-1) (coefficientPower (radiusCoefficients f) n-δ)-
        momentCoefficient f n • Pi.single (-1) 1:=by
    rw [difference_disk hn,←WienerTangentialProjection.shift_sub]
    funext m
    simp only [difference,Pi.sub_apply]
    ring
  rw [he]
  have hp:=radius_power_change hρ0 hf n
  have hshift:=WienerRadialProjection.shift_weighted hρ0 1 (-(n:ℤ)-1) hp.1
  have hδ:=WienerRadialProjection.single_weighted ρ 1 (-1)
  have hsub:=sub_bound hshift.1 (weighted_smul hδ.1 (momentCoefficient f n))
  have hE:=wienerNorm_nonneg ρ 1 f
  have hSh:=shifted_power_bound hρ hE hsmall n
  have hMom:=RadialExteriorMomentSmall.moment_weighted_bound hρ0 hρ hf hfr hs hsmall hn
  have hnorm:wienerNorm ρ 1 (momentCoefficient f n • Pi.single (-1) 1)=
      ‖momentCoefficient f n‖*weight ρ 1 (-1):=by rw [smul_norm,hδ.2]
  refine ⟨hsub.1,?_⟩
  calc
    _ ≤ weight ρ 1 (-(n:ℤ)-1)*((n:ℝ)*(1+wienerNorm ρ 1 f)^n*wienerNorm ρ 1 f)+
        ‖momentCoefficient f n‖*weight ρ 1 (-1):=by
      exact hsub.2.trans (add_le_add (hshift.2.trans
        (mul_le_mul_of_nonneg_left hp.2 (weight_pos _ _ _).le)) hnorm.le)
    _ = ((n:ℝ)*wienerNorm ρ 1 f)*(weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n)+
        ‖momentCoefficient f n‖*weight ρ 1 (-1):=by ring
    _ ≤ ((n:ℝ)*wienerNorm ρ 1 f)*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n)+
        6*(3/2:ℝ)^n*wienerNorm ρ 1 f:=by gcongr
    _ ≤ _:=by
      have hN:0≤(n:ℝ):=Nat.cast_nonneg n
      have hC:(n:ℝ)*((n:ℝ)+2)*(4/3)+6≤8*((n:ℝ)+2)^2:=by nlinarith [sq_nonneg (n:ℝ)]
      have hh:=mul_le_mul_of_nonneg_right hC
        (by positivity : 0≤(3/2:ℝ)^n*wienerNorm ρ 1 f)
      nlinarith only [hh]


theorem tangent_change {ρ:ℝ} {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 2 m*‖f m‖)):
    Summable (fun m=>weight ρ 1 m*‖(tangent f-tangent 0) m‖) ∧
    wienerNorm ρ 1 (tangent f-tangent 0)≤2*wienerNorm ρ 2 f := by
  have he:tangent f-tangent 0=f+Complex.I • FourierAngularDerivative.derivativeCoefficients f:=by
    funext m
    simp only [tangent,radiusCoefficients,FourierAngularDerivative.derivativeCoefficients,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,mul_zero,smul_zero,add_zero]
    ring
  rw [he]
  have hf1:=summable_lower (k:=1) hf
  have hD:=derivative_weighted 1 hf
  have ha:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hf1.1 (weighted_smul hD.1 Complex.I)
  have hn:wienerNorm ρ 1 (Complex.I • FourierAngularDerivative.derivativeCoefficients f)≤wienerNorm ρ 2 f:=by
    rw [smul_norm,Complex.norm_I,one_mul]
    exact hD.2
  exact ⟨ha.1,ha.2.trans (by change wienerNorm ρ 1 f+wienerNorm ρ 1 (Complex.I • _ )≤_; linarith only [hf1.2,hn])⟩

theorem normal_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 2 m*‖f m‖)) (hfr:∀m,f (-m)=star (f m))
    (hs:(∑'m,‖f m‖)<1) (hsmall:wienerNorm ρ 1 f≤1/16) (c:ℂ) {n:ℕ} (hn:0<n):
    Summable (fun m=>weight ρ 1 m*‖(normalCoefficients c f n-normalCoefficients c 0 n) m‖) ∧
    wienerNorm ρ 1 (normalCoefficients c f n-normalCoefficients c 0 n)≤
      16*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*wienerNorm ρ 2 f := by
  have hf1:=summable_lower (k:=1) hf
  have hT:Summable (fun m=>weight ρ 1 m*‖tangent f m‖):=
    (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _
      (weighted_radius hf1.1) (weighted_smul (derivative_weighted 1 hf).1 Complex.I)).1
  have ht0:tangent (0:ℤ→ℂ)=δ:=by
    funext m
    simp [tangent,radiusCoefficients,FourierAngularDerivative.derivativeCoefficients]
  have hT0:Summable (fun m=>weight ρ 1 m*‖tangent (0:ℤ→ℂ) m‖):=by
    rw [ht0]
    exact (WienerRadialProjection.single_weighted ρ 1 0).1
  have hD:=weighted_smul (weighted_difference hρ0 hf1.1 n) c
  have hD0:=weighted_smul (weighted_difference hρ0 (k:=1) (f:=0) (by simp only [Pi.zero_apply,norm_zero,mul_zero,summable_zero]) n) c
  have hprod (a b:ℤ):weight ρ 1 (a+b)≤weight ρ 1 a*weight ρ 1 b+weight ρ 1 a*weight ρ 1 b:=
    (weight_submultiplicative hρ0 1 a b).trans
      (le_add_of_nonneg_right (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le))
  have hp:=product_difference_bounds (weight ρ 1) (weight ρ 1) (one_le_weight hρ0 1) (fun _=>le_rfl)
    (weight_submultiplicative hρ0 1) hprod (tangent f) (tangent 0)
    (c • difference f n) (c • difference 0 n) hT hT hT0 hT0 hD hD hD0 hD0
  have he:normalCoefficients c f n-normalCoefficients c 0 n=
      WienerRadialProjection.realPart
        (convolution (tangent f) (c • difference f n)-convolution (tangent 0) (c • difference 0 n)):=
    WienerTangentialProjection.realPart_sub _ _
  rw [he]
  have hreal:=WienerRadialProjection.realPart_weighted ρ 1 hp.1
  have hΔ:=difference_change hρ0 hρ hf1.1 hfr hs hsmall hn
  have hΔT:=tangent_change hf
  have hδ:=WienerRadialProjection.single_weighted ρ 1 0
  have hnδ:wienerNorm ρ 1 δ=1:=by simpa only [weight,Int.cast_zero,abs_zero,
    add_zero,pow_one,mul_zero,Real.exp_zero,mul_one] using hδ.2
  have hDn:wienerNorm ρ 1 (difference 0 n)≤((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n:=by
    rw [difference_disk hn]
    have hb:=(WienerRadialProjection.shift_weighted hρ0 1 (-(n:ℤ)-1) hδ.1).2
    rw [hnδ,mul_one] at hb
    have hx:=shifted_power_bound hρ (E:=0) (by norm_num) (by norm_num) n
    simp only [add_zero,one_pow,mul_one] at hx
    exact hb.trans hx
  have hE1:=wienerNorm_nonneg ρ 1 f
  have hE2:=wienerNorm_nonneg ρ 2 f
  have hTE:(1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*wienerNorm ρ 1 f≤(9/8)*wienerNorm ρ 2 f:=by
    have h1:=mul_le_mul_of_nonneg_left hsmall hE1
    have h2:=mul_le_mul_of_nonneg_left hsmall hE2
    nlinarith only [h1,h2,hf1.2]
  have hDnC:wienerNorm ρ 1 (c • difference 0 n)≤‖c‖*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n):=by
    rw [smul_norm]
    exact mul_le_mul_of_nonneg_left hDn (norm_nonneg c)
  have hΔC:wienerNorm ρ 1 (c • difference f n-c • difference 0 n)≤
      ‖c‖*(8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 f):=by
    rw [←smul_sub,smul_norm]
    exact mul_le_mul_of_nonneg_left hΔ.2 (norm_nonneg c)
  refine ⟨hreal.1,?_⟩
  calc
    _ ≤ wienerNorm ρ 1 (tangent f)*wienerNorm ρ 1 (c • difference f n-c • difference 0 n)+
        wienerNorm ρ 1 (tangent f-tangent 0)*wienerNorm ρ 1 (c • difference 0 n):=
      hreal.2.trans hp.2.2.1
    _ ≤ (1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*
        (‖c‖*(8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 f))+
        (2*wienerNorm ρ 2 f)*(‖c‖*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n)):=by
      exact add_le_add (mul_le_mul (tangent_bound hf) hΔC (wienerNorm_nonneg _ _ _) (by positivity))
        (mul_le_mul hΔT.2 hDnC (wienerNorm_nonneg _ _ _) (by positivity))
    _ = (8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)*
        ((1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*wienerNorm ρ 1 f)+
        (2*wienerNorm ρ 2 f)*(‖c‖*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n)):=by ring
    _ ≤ (8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)*((9/8)*wienerNorm ρ 2 f)+
        (2*wienerNorm ρ 2 f)*(‖c‖*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n)):=
      add_le_add (mul_le_mul_of_nonneg_left hTE
        (by positivity : 0≤8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)) le_rfl
    _ ≤ _:=by
      have hN:0≤(n:ℝ):=Nat.cast_nonneg n
      have hnum:9*((n:ℝ)+2)^2+2*((n:ℝ)+2)*(4/3)≤16*((n:ℝ)+2)^2:=by
        nlinarith [sq_nonneg (n:ℝ)]
      have hh:=mul_le_mul_of_nonneg_right hnum (by positivity : 0≤(3/2:ℝ)^n*‖c‖*wienerNorm ρ 2 f)
      nlinarith only [hh]


theorem chart_normal_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:WeightedWienerSpace.Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0)
    (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) g m‖))
    (c:ℂ) {n:ℕ} (hn:0<n):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    Summable (fun m=>weight ρ 1 m*‖(normalCoefficients c f n-normalCoefficients c 0 n) m‖) ∧
    wienerNorm ρ 1 (normalCoefficients c f n-normalCoefficients c 0 n)≤
      66*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*
        wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g) := by
  dsimp only
  have hR1:=WienerAreaChartRegularity.radial_first_order hρ0 g hg
  have hR2:=WienerAreaChartRegularity.radial_second_order hρ0 g hg hgl hg2
  have hreal:=WienerAreaChartGeometry.radial_reality hρ0 g hg hgr
  have hc:=WienerAreaChart.coordinate_spec hρ0 g hg
  have hs:=WienerRadialChart.coefficient_sum_small hρ0 (WienerAreaChart.coordinate hρ0 g)
    (by linarith only [hc.1,hg]:‖WienerAreaChart.coordinate hρ0 g‖≤1/16)
  have hsmall:wienerNorm ρ 1 (WienerAreaChartGeometry.radialCoefficients hρ0 g)≤1/16:=by
    linarith only [hR1.2.1,hg]
  have hb:=normal_change hρ0 hρ hR2.1 hreal hs hsmall c hn
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hh:=mul_le_mul_of_nonneg_left hR2.2
    (by positivity : 0≤16*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)
  exact hh.trans_eq (by ring)

end EulerLean.Patch.RadialExteriorMonomialChange
