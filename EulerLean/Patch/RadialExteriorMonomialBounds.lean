/-
Actual monomial exterior norm bounds, source PDF85.
Weighted powers use the proved convolution algebra. The actual moment Cn
is bounded through its genuine weighted DOMAIN integral and actual radius
bound; no moment, mean or forcing estimate is supplied as an oracle.
This prepares summation against the genuine exterior Cauchy coefficients.
No infinite exterior-series bound or cutoff-uniform evolution is asserted.
-/
import EulerLean.Patch.RadialExteriorMonomial

noncomputable section
namespace EulerLean.Patch.RadialExteriorMonomialBounds
open Set Filter MeasureTheory Euler RadialExteriorMonomial RadialMonomialMean RadialExteriorOperator
open CircularMultiplier WienerLogSeries WienerLogDifference WienerProjections WienerNormalRemainder
open WienerConvolution FourierRadialConstraints FourierReconstruction

theorem wienerNorm_nonneg (ρ : ℝ) (k : ℕ) (f : ℤ → ℂ) : 0≤wienerNorm ρ k f :=
  tsum_nonneg (fun m => mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))

theorem smul_norm (ρ : ℝ) (k : ℕ) (c : ℂ) (f : ℤ → ℂ) :
    wienerNorm ρ k (c • f)=‖c‖*wienerNorm ρ k f := by
  exact coefficientNorm_const_mul (weight ρ k) c f

theorem sub_bound {ρ : ℝ} {k : ℕ} {f g : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) (hg : Summable (fun m => weight ρ k m*‖g m‖)) :
    Summable (fun m => weight ρ k m*‖(f-g) m‖) ∧ wienerNorm ρ k (f-g)≤wienerNorm ρ k f+wienerNorm ρ k g := by
  have hn : Summable (fun m => weight ρ k m*‖(-g) m‖) := by simpa only [Pi.neg_apply,norm_neg] using hg
  simpa only [sub_eq_add_neg,coefficientNorm,wienerNorm,Pi.neg_apply,norm_neg] using
    weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) f (-g) hf hn

theorem radius_bound {ρ : ℝ} {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) :
    wienerNorm ρ k (radiusCoefficients f)≤1+wienerNorm ρ k f := by
  have hδ := WienerRadialProjection.single_weighted ρ k 0
  have ha := (weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _ hδ.1 hf).2
  change wienerNorm ρ k (radiusCoefficients f)≤wienerNorm ρ k (Pi.single 0 1)+wienerNorm ρ k f at ha
  exact ha.trans_eq (by rw [hδ.2]; simp [weight])

theorem radius_power_bound {ρ : ℝ} (hρ : 0≤ρ) {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ k m*‖f m‖)) (n : ℕ) :
    wienerNorm ρ k (coefficientPower (radiusCoefficients f) n)≤(1+wienerNorm ρ k f)^n := by
  have hprod (a b : ℤ) : weight ρ k (a+b)≤weight ρ k a*weight ρ k b+weight ρ k a*weight ρ k b :=
    (weight_submultiplicative hρ k a b).trans (le_add_of_nonneg_right
      (mul_nonneg (weight_pos ρ k a).le (weight_pos ρ k b).le))
  have hp := zero_order_power_bound (weight ρ k) (weight ρ k) (one_le_weight hρ k) (fun _ => le_rfl)
    (by simp [weight]) (weight_submultiplicative hρ k) hprod _ (weighted_radius hf) n
  exact hp.2.trans (pow_le_pow_left₀ (wienerNorm_nonneg _ _ _) (radius_bound hf) n)

theorem tangent_bound {ρ : ℝ} {k : ℕ} {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ (k+1) m*‖f m‖)) :
    wienerNorm ρ k (tangent f)≤1+wienerNorm ρ k f+wienerNorm ρ (k+1) f := by
  have hf0 := (summable_lower hf).1
  have hd := derivative_weighted k hf
  have ha := (weighted_add (weight ρ k) (fun m => (weight_pos ρ k m).le) _ _
    (weighted_radius hf0) (weighted_smul hd.1 Complex.I)).2
  have hs : wienerNorm ρ k (Complex.I • FourierAngularDerivative.derivativeCoefficients f)≤wienerNorm ρ (k+1) f := by
    rw [smul_norm,Complex.norm_I,one_mul]
    exact hd.2
  exact ha.trans ((add_le_add (radius_bound hf0) hs).trans_eq (by ring))

theorem moment_bound {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (hr : ∀ m,f (-m)=star (f m))
    (hs : (∑' m,‖f m‖)<1) (n : ℕ) :
    ‖momentCoefficient f n‖≤(∫ y:Plane,RadialAreaCentroid.density (profile f) y)*(1+wienerNorm ρ 1 f)^n := by
  have hp := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  have hm := profile_monomial_integral hp hr hs n
  have hμ := RadialAreaCentroid.integrable_density (continuous_profile f)
  have hB : 0≤1+wienerNorm ρ 1 f := by linarith only [wienerNorm_nonneg ρ 1 f]
  have hR (t : ℝ) : profile f t≤1+wienerNorm ρ 1 f := by
    have hb := RadialNormalGraphLipschitz.norm_reconstruct_le hρ hf (t : AddCircle (2*Real.pi))
    have hre := (Complex.re_le_norm (reconstruct f (t : AddCircle (2*Real.pi)))).trans hb
    change 1+(reconstruct f (t : AddCircle (2*Real.pi))).re≤_
    linarith only [hre]
  rw [← hm.2]
  calc
    _ ≤ ∫ y:Plane,‖RadialAreaCentroid.density (profile f) y • (star y)^n‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y:Plane,RadialAreaCentroid.density (profile f) y*(1+wienerNorm ρ 1 f)^n := by
      apply integral_mono hm.1.norm (hμ.mul_const _)
      intro y
      dsimp only
      by_cases hy : y∈RadialDomain.domain (profile f)
      · rw [norm_smul,Real.norm_of_nonneg (density_nonneg _ _),norm_pow,norm_star]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (hy.le.trans (hR _)) n)
          (density_nonneg _ _)
      · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul,norm_zero,zero_mul,le_refl]
    _ = _ := integral_mul_const _ _

theorem difference_bound {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 1 m*‖f m‖)) (n : ℕ) :
    wienerNorm ρ 1 (difference f n)≤weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n+
      ‖momentCoefficient f n‖*weight ρ 1 (-1) := by
  have hp := weighted_power hρ (weighted_radius hf) n
  have hshift := WienerRadialProjection.shift_weighted hρ 1 (-(n:ℤ)-1) hp
  have hδ := WienerRadialProjection.single_weighted ρ 1 (-1)
  have hsub := sub_bound hshift.1 (weighted_smul hδ.1 (momentCoefficient f n))
  have hpower := mul_le_mul_of_nonneg_left (radius_power_bound hρ hf n) (weight_pos ρ 1 (-(n:ℤ)-1)).le
  have hc : wienerNorm ρ 1 (momentCoefficient f n • Pi.single (-1) 1)=‖momentCoefficient f n‖*weight ρ 1 (-1) := by
    rw [smul_norm,hδ.2]
  exact hsub.2.trans (add_le_add (hshift.2.trans hpower) (le_of_eq hc))

theorem normal_bound {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m*‖f m‖)) (c : ℂ) (n : ℕ) :
    wienerNorm ρ 1 (normalCoefficients c f n)≤(1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*‖c‖*
      (weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n+‖momentCoefficient f n‖*weight ρ 1 (-1)) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hT : Summable (fun m => weight ρ 1 m*‖tangent f m‖) :=
    (weighted_add (weight ρ 1) (fun m => (weight_pos ρ 1 m).le) _ _
      (weighted_radius hf1) (weighted_smul (derivative_weighted 1 hf).1 Complex.I)).1
  have hD := weighted_difference hρ hf1 n
  have hB := weighted_smul hD c
  have hconv := (weighted_algebra_bound (weight ρ 1) (one_le_weight hρ 1)
    (weight_submultiplicative hρ 1) (tangent f) (c • difference f n) hT hB).2
  have hreal := WienerRadialProjection.realPart_weighted ρ 1 hconv.1
  have hcb : wienerNorm ρ 1 (c • difference f n)≤‖c‖*
      (weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n+‖momentCoefficient f n‖*weight ρ 1 (-1)) := by
    rw [smul_norm]
    exact mul_le_mul_of_nonneg_left (difference_bound hρ hf1 n) (norm_nonneg c)
  have hE1 := wienerNorm_nonneg ρ 1 f
  have hE2 := wienerNorm_nonneg ρ 2 f
  exact (hreal.2.trans hconv.2).trans ((mul_le_mul (tangent_bound hf) hcb (wienerNorm_nonneg _ _ _)
    (by positivity : 0≤1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)).trans_eq (by ring))

theorem shift_weight (ρ : ℝ) (n : ℕ) :
    weight ρ 1 (-(n:ℤ)-1)=((n:ℝ)+2)*Real.exp (ρ*((n:ℝ)+1)) := by
  have ha : |((-(n:ℤ)-1:ℤ):ℝ)|=(n:ℝ)+1 := by
    push_cast
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
    rw [abs_of_neg (by linarith only [hn] : -(n:ℝ)-1<0)]
    ring
  simp only [weight,pow_one,ha]
  ring

theorem single_weight_le_shift {ρ : ℝ} (hρ : 0≤ρ) (n : ℕ) :
    weight ρ 1 (-1)≤weight ρ 1 (-(n:ℤ)-1) := by
  rw [shift_weight]
  have he : Real.exp ρ≤Real.exp (ρ*((n:ℝ)+1)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hρ (Nat.cast_nonneg n)])
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  have hfac : (2:ℝ)≤(n:ℝ)+2 := by linarith only [hn]
  have hh := mul_le_mul hfac he (Real.exp_pos _).le (by positivity : (0:ℝ)≤n+2)
  simpa only [weight,pow_one,Int.cast_neg,Int.cast_one,abs_neg,abs_one,one_add_one_eq_two,mul_one] using hh

theorem exponential_quarter {ρ : ℝ} (hρ : ρ≤1/4) : Real.exp ρ≤4/3 := by
  have hb := Real.exp_bound_div_one_sub_of_interval (x := (1/4:ℝ)) (by norm_num) (by norm_num)
  norm_num at hb
  exact (Real.exp_le_exp.mpr hρ).trans hb

theorem shifted_power_bound {ρ E : ℝ} (hρ : ρ≤1/4) (hE0 : 0≤E) (hE : E≤1/16) (n : ℕ) :
    weight ρ 1 (-(n:ℤ)-1)*(1+E)^n≤((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n := by
  have he := exponential_quarter hρ
  have hbase : Real.exp ρ*(1+E)≤3/2 := by
    have hh := mul_le_mul he (show 1+E≤17/16 by linarith) (by positivity : 0≤1+E) (by norm_num : (0:ℝ)≤4/3)
    norm_num at hh
    linarith only [hh]
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by positivity : 0≤1+E)) hbase n
  have hformula : weight ρ 1 (-(n:ℤ)-1)*(1+E)^n=((n:ℝ)+2)*Real.exp ρ*(Real.exp ρ*(1+E))^n := by
    rw [shift_weight,show ρ*((n:ℝ)+1)=ρ+(n:ℝ)*ρ by ring,Real.exp_add,Real.exp_nat_mul,mul_pow]
    ring
  rw [hformula]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hp (by positivity) (by positivity)

theorem normal_unit_mass_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4) {f : ℤ → ℂ}
    (hf : Summable (fun m => weight ρ 2 m*‖f m‖)) (hr : ∀ m,f (-m)=star (f m))
    (hs : (∑' m,‖f m‖)<1) (hsmall : wienerNorm ρ 1 f≤1/16)
    (hmass : (∫ y:Plane,RadialAreaCentroid.density (profile f) y)=1) (c : ℂ) (n : ℕ) :
    wienerNorm ρ 1 (normalCoefficients c f n)≤6*((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*(1+wienerNorm ρ 2 f) := by
  have hf1 := (summable_lower (k:=1) hf).1
  have hE1 := wienerNorm_nonneg ρ 1 f
  have hE2 := wienerNorm_nonneg ρ 2 f
  have hm := moment_bound hρ0 hf1 hr hs n
  rw [hmass,one_mul] at hm
  have hsw := single_weight_le_shift hρ0 n
  have hT : 1+wienerNorm ρ 1 f+wienerNorm ρ 2 f≤2*(1+wienerNorm ρ 2 f) := by linarith only [hsmall,hE2]
  have hprod := shifted_power_bound hρ hE1 hsmall n
  have hW : 0≤weight ρ 1 (-(n:ℤ)-1) := (weight_pos _ _ _).le
  have hW1 : 0≤weight ρ 1 (-1) := (weight_pos _ _ _).le
  calc
    _ ≤ (1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*‖c‖*
        (weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n+‖momentCoefficient f n‖*weight ρ 1 (-1)) :=
      normal_bound hρ0 hf c n
    _ ≤ (2*(1+wienerNorm ρ 2 f))*‖c‖*
        (weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n+(1+wienerNorm ρ 1 f)^n*weight ρ 1 (-(n:ℤ)-1)) := by
      gcongr
    _ = (4*‖c‖*(1+wienerNorm ρ 2 f))*(weight ρ 1 (-(n:ℤ)-1)*(1+wienerNorm ρ 1 f)^n) := by ring
    _ ≤ (4*‖c‖*(1+wienerNorm ρ 2 f))*(((n:ℝ)+2)*(4/3)*(3/2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := by
      have hpos : 0≤((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*(1+wienerNorm ρ 2 f) := by positivity
      nlinarith only [hpos]

theorem chart_normal_bound {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ≤1/4)
    (g : WeightedWienerSpace.Space ℤ) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m => weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) g m‖))
    (c : ℂ) (n : ℕ) :
    let f := WienerAreaChartGeometry.radialCoefficients hρ0 g
    Summable (fun m => weight ρ 1 m*‖normalCoefficients c f n m‖) ∧
      wienerNorm ρ 1 (normalCoefficients c f n)≤25*((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*
        (1+wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)) := by
  dsimp only
  have hR1 := WienerAreaChartRegularity.radial_first_order hρ0 g hg
  have hR2 := WienerAreaChartRegularity.radial_second_order hρ0 g hg hgl hg2
  have hreal := WienerAreaChartGeometry.radial_reality hρ0 g hg hgr
  have hc := WienerAreaChart.coordinate_spec hρ0 g hg
  have hsmall := WienerRadialChart.coefficient_sum_small hρ0 (WienerAreaChart.coordinate hρ0 g)
    (by linarith only [hc.1,hg] : ‖WienerAreaChart.coordinate hρ0 g‖≤1/16)
  have hRsmall : wienerNorm ρ 1 (WienerAreaChartGeometry.radialCoefficients hρ0 g)≤1/16 := by
    linarith only [hR1.2.1,hg]
  have hm := WienerAreaChartGeometry.unit_mass hρ0 g hg hgl hgr
  have hb := normal_unit_mass_bound hρ0 hρ hR2.1 hreal hsmall hRsmall hm.2 c n
  have hD := wienerNorm_nonneg ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)
  refine ⟨weighted_normal hρ0 1 hR2.1 c n,?_⟩
  calc
    _ ≤ 6*((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*(1+wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 g)) := hb
    _ ≤ 6*((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖*
        (1+(33/8:ℝ)*wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hR2.2) (by positivity)
    _ ≤ _ := by
      have hp : 0≤((n:ℝ)+2)*(3/2:ℝ)^n*‖c‖ := by positivity
      have hdp := mul_nonneg hp hD
      nlinarith only [hp,hdp]

end EulerLean.Patch.RadialExteriorMonomialBounds
