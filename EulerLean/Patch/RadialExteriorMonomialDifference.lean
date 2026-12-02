/-
Actual monomial normal differences for one fixed exterior field, PDF85--86.
Both original weighted rows and the actual tangent/mean-subtracted factors
are summable before the convolution difference and real projection.
Only the two W1 norms are small. The actual W2 difference and BOTH tame
terms are retained; no W2-smallness or assigned graph-derivative bound occurs.

The SAME selected area chart gives a bound by
2048*(n+2)^2*(3/2)^n*|c|*(D2+(G2+H2)*D1).
Its strict Cauchy summation margin remains available. Infinite exterior
summation, time evolution and the proportional patch comparison are separate.
-/
import EulerLean.Patch.RadialExteriorGraphFactors

noncomputable section
namespace EulerLean.Patch.RadialExteriorMonomialDifference
open Set Filter MeasureTheory Euler CircularMultiplier WienerLogSeries WienerLogDifference
open WienerConvolution WienerProjections WienerNormalRemainder RadialExteriorMonomial
open RadialExteriorMonomialBounds RadialMonomialMean RadialExteriorGraphFactors

theorem tangent_difference {ρ:ℝ} {f g:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 2 m*‖f m‖)) (hg:Summable (fun m=>weight ρ 2 m*‖g m‖)):
    Summable (fun m=>weight ρ 1 m*‖(tangent f-tangent g) m‖) ∧
    wienerNorm ρ 1 (tangent f-tangent g)≤2*wienerNorm ρ 2 (f-g) := by
  have he:tangent f-tangent g=(f-g)+Complex.I • FourierAngularDerivative.derivativeCoefficients (f-g):=by
    funext m
    simp only [tangent,radiusCoefficients,FourierAngularDerivative.derivativeCoefficients,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
    ring
  rw [he]
  have hd:=weighted_sub (weight ρ 2) (fun m=>(weight_pos ρ 2 m).le) _ _ hf hg
  have hf1:=summable_lower (k:=1) hd
  have hD:=derivative_weighted 1 hd
  have ha:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hf1.1 (weighted_smul hD.1 Complex.I)
  have hn:wienerNorm ρ 1 (Complex.I • FourierAngularDerivative.derivativeCoefficients (f-g))≤wienerNorm ρ 2 (f-g):=by
    rw [smul_norm,Complex.norm_I,one_mul]
    exact hD.2
  exact ⟨ha.1,ha.2.trans (by change wienerNorm ρ 1 (f-g)+wienerNorm ρ 1 (Complex.I • _ )≤_; linarith only [hf1.2,hn])⟩

theorem normal_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f g:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 2 m*‖f m‖)) (hg:Summable (fun m=>weight ρ 2 m*‖g m‖))
    (hfr:∀m,f (-m)=star (f m)) (hgr:∀m,g (-m)=star (g m))
    (hfs:(∑'m,‖f m‖)<1) (hgs:(∑'m,‖g m‖)<1)
    (hfsmall:wienerNorm ρ 1 f≤1/16) (hgsmall:wienerNorm ρ 1 g≤1/16) (c:ℂ) {n:ℕ} (hn:0<n):
    Summable (fun m=>weight ρ 1 m*‖(normalCoefficients c f n-normalCoefficients c g n) m‖) ∧
    wienerNorm ρ 1 (normalCoefficients c f n-normalCoefficients c g n)≤
      16*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*
        (wienerNorm ρ 2 (f-g)+(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f-g)) := by
  have hf1:=summable_lower (k:=1) hf
  have hg1:=summable_lower (k:=1) hg
  have hT (v:ℤ→ℂ) (hv:Summable (fun m=>weight ρ 2 m*‖v m‖)):
      Summable (fun m=>weight ρ 1 m*‖tangent v m‖):=
    (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _
      (weighted_radius (summable_lower (k:=1) hv).1) (weighted_smul (derivative_weighted 1 hv).1 Complex.I)).1
  have hD:=weighted_smul (weighted_difference hρ0 hf1.1 n) c
  have hG:=weighted_smul (weighted_difference hρ0 hg1.1 n) c
  have hprod (a b:ℤ):weight ρ 1 (a+b)≤weight ρ 1 a*weight ρ 1 b+weight ρ 1 a*weight ρ 1 b:=
    (weight_submultiplicative hρ0 1 a b).trans
      (le_add_of_nonneg_right (mul_nonneg (weight_pos ρ 1 a).le (weight_pos ρ 1 b).le))
  have hp:=product_difference_bounds (weight ρ 1) (weight ρ 1) (one_le_weight hρ0 1) (fun _=>le_rfl)
    (weight_submultiplicative hρ0 1) hprod (tangent f) (tangent g)
    (c • difference f n) (c • difference g n) (hT f hf) (hT f hf) (hT g hg) (hT g hg) hD hD hG hG
  have he:normalCoefficients c f n-normalCoefficients c g n=
      WienerRadialProjection.realPart
        (convolution (tangent f) (c • difference f n)-convolution (tangent g) (c • difference g n)):=
    WienerTangentialProjection.realPart_sub _ _
  rw [he]
  have hreal:=WienerRadialProjection.realPart_weighted ρ 1 hp.1
  have hΔ:=difference_difference hρ0 hρ hf1.1 hg1.1 hfr hgr hfs hgs hfsmall hgsmall n
  have hΔT:=tangent_difference hf hg
  have hGn:=difference_size hρ0 hρ hg1.1 hgr hgs hgsmall hn
  have hd:=weighted_sub (weight ρ 2) (fun m=>(weight_pos ρ 2 m).le) _ _ hf hg
  have hdle:=(summable_lower (k:=1) hd).2
  have hD1:=wienerNorm_nonneg ρ 1 (f-g)
  have hD2:=wienerNorm_nonneg ρ 2 (f-g)
  have hF1:=wienerNorm_nonneg ρ 1 f
  have hF2:=wienerNorm_nonneg ρ 2 f
  have hG2:=wienerNorm_nonneg ρ 2 g
  have hTE:(1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*wienerNorm ρ 1 (f-g)≤
      (17/16)*wienerNorm ρ 2 (f-g)+wienerNorm ρ 2 f*wienerNorm ρ 1 (f-g):=by
    have hh:=mul_le_mul_of_nonneg_right hfsmall hD1
    nlinarith only [hh,hdle]
  have hGC:wienerNorm ρ 1 (c • difference g n)≤‖c‖*(2*((n:ℝ)+2)*(3/2:ℝ)^n):=by
    rw [smul_norm]
    exact mul_le_mul_of_nonneg_left hGn (norm_nonneg c)
  have hΔC:wienerNorm ρ 1 (c • difference f n-c • difference g n)≤
      ‖c‖*(8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 (f-g)):=by
    rw [←smul_sub,smul_norm]
    exact mul_le_mul_of_nonneg_left hΔ.2 (norm_nonneg c)
  refine ⟨hreal.1,?_⟩
  calc
    _ ≤ wienerNorm ρ 1 (tangent f)*wienerNorm ρ 1 (c • difference f n-c • difference g n)+
        wienerNorm ρ 1 (tangent f-tangent g)*wienerNorm ρ 1 (c • difference g n):=
      hreal.2.trans hp.2.2.1
    _ ≤ (1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*
        (‖c‖*(8*((n:ℝ)+2)^2*(3/2:ℝ)^n*wienerNorm ρ 1 (f-g)))+
        (2*wienerNorm ρ 2 (f-g))*(‖c‖*(2*((n:ℝ)+2)*(3/2:ℝ)^n)):=by
      exact add_le_add (mul_le_mul (tangent_bound hf) hΔC (wienerNorm_nonneg _ _ _) (by positivity))
        (mul_le_mul hΔT.2 hGC (wienerNorm_nonneg _ _ _) (by positivity))
    _ = (8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)*
        ((1+wienerNorm ρ 1 f+wienerNorm ρ 2 f)*wienerNorm ρ 1 (f-g))+
        (2*wienerNorm ρ 2 (f-g))*(‖c‖*(2*((n:ℝ)+2)*(3/2:ℝ)^n)):=by ring
    _ ≤ (8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)*
        ((17/16)*wienerNorm ρ 2 (f-g)+wienerNorm ρ 2 f*wienerNorm ρ 1 (f-g))+
        (2*wienerNorm ρ 2 (f-g))*(‖c‖*(2*((n:ℝ)+2)*(3/2:ℝ)^n)):=
      add_le_add (mul_le_mul_of_nonneg_left hTE
        (by positivity : 0≤8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)) le_rfl
    _ ≤ _:=by
      have hN:0≤(n:ℝ):=Nat.cast_nonneg n
      have hnum:(8*(17/16:ℝ)*((n:ℝ)+2)^2+4*((n:ℝ)+2))≤16*((n:ℝ)+2)^2:=by
        nlinarith [sq_nonneg (n:ℝ)]
      have hh:=mul_le_mul_of_nonneg_right hnum
        (by positivity : 0≤(3/2:ℝ)^n*‖c‖*wienerNorm ρ 2 (f-g))
      have hCross:8*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*wienerNorm ρ 2 f*wienerNorm ρ 1 (f-g)≤
          16*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*(wienerNorm ρ 2 f+wienerNorm ρ 2 g)*wienerNorm ρ 1 (f-g):=by
        gcongr <;> linarith only [hF2,hG2]
      nlinarith only [hh,hCross]


theorem chart_normal_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g h:WeightedWienerSpace.Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖WeightedWienerSpace.coefficients (weight ρ 1) h m‖))
    (c:ℂ) {n:ℕ} (hn:0<n):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let F:=WienerAreaChartGeometry.radialCoefficients hρ0 h
    Summable (fun m=>weight ρ 1 m*‖(normalCoefficients c f n-normalCoefficients c F n) m‖) ∧
    wienerNorm ρ 1 (normalCoefficients c f n-normalCoefficients c F n)≤
      2048*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*
        (wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) (g-h))+
          (wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)+
            wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) h))*‖g-h‖) := by
  dsimp only
  have hRg:=WienerAreaChartRegularity.radial_second_order hρ0 g hg hgl hg2
  have hRh:=WienerAreaChartRegularity.radial_second_order hρ0 h hh hhl hh2
  have hsmall (v:WeightedWienerSpace.Space ℤ) (hv:‖v‖≤1/64):
      wienerNorm ρ 1 (WienerAreaChartGeometry.radialCoefficients hρ0 v)≤1/16:=by
    linarith only [(WienerAreaChartRegularity.radial_first_order hρ0 v hv).2.1,hv]
  have hs (v:WeightedWienerSpace.Space ℤ) (hv:‖v‖≤1/64):
      (∑'m,‖WienerAreaChartGeometry.radialCoefficients hρ0 v m‖)<1:=by
    have hc:=WienerAreaChart.coordinate_spec hρ0 v hv
    exact WienerRadialChart.coefficient_sum_small hρ0 (WienerAreaChart.coordinate hρ0 v)
      (by linarith only [hc.1,hv])
  have hb:=normal_difference hρ0 hρ hRg.1 hRh.1
    (WienerAreaChartGeometry.radial_reality hρ0 g hg hgr)
    (WienerAreaChartGeometry.radial_reality hρ0 h hh hhr)
    (hs g hg) (hs h hh) (hsmall g hg) (hsmall h hh) c hn
  have hΔ1:=WienerAreaChartDifference.radial_difference_first_order hρ0 g h hg hh
  have hΔ2:=WienerAreaChartDifference.radial_difference_second_order hρ0 g h hg hh hgl hhl hg2 hh2
  have hSum: wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 g)+
      wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 h)≤
      (33/8)*(wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)+
        wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) h)):=by
    linarith only [hRg.2,hRh.2]
  have hSP:=add_nonneg (wienerNorm_nonneg ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g))
    (wienerNorm_nonneg ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) h))
  have hCross:=mul_le_mul hSum hΔ1.2 (wienerNorm_nonneg _ _ _)
    (mul_nonneg (by norm_num : (0:ℝ)≤33/8) hSP)
  have hi:wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 g-
        WienerAreaChartGeometry.radialCoefficients hρ0 h)+
      (wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 g)+
        wienerNorm ρ 2 (WienerAreaChartGeometry.radialCoefficients hρ0 h))*
          wienerNorm ρ 1 (WienerAreaChartGeometry.radialCoefficients hρ0 g-
            WienerAreaChartGeometry.radialCoefficients hρ0 h)≤
      128*(wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) (g-h))+
        (wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) g)+
          wienerNorm ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) h))*‖g-h‖):=by
    have hD:=wienerNorm_nonneg ρ 2 (WeightedWienerSpace.coefficients (weight ρ 1) (g-h))
    nlinarith only [hΔ2.2,hCross,hD,mul_nonneg hSP (norm_nonneg (g-h))]
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hc:=mul_le_mul_of_nonneg_left hi
    (by positivity : 0≤16*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖)
  exact hc.trans_eq (by ring)

end EulerLean.Patch.RadialExteriorMonomialDifference
