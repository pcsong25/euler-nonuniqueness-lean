/-
Actual same-field exterior graph differences, source (7.20), PDF85--88.
The SAME two area charts are used in the actual monomial arrays. Their
absolute row sums and weighted Banach series are justified before the
two exterior series are subtracted. The strict3/2 Cauchy margin then gives
one universal constant, independent of the Fourier cutoff and parameters.

The FULL original Fourier arrays, before any finite or high projection,
and the literal disk-subtracted changes satisfy
C*A*eta^2*(D2+(G2+H2)*D1). Both genuine W2 memberships are required,
but only the W1 norms are small. No second-order smallness, assigned
exterior coefficient, time derivative or proportional evolution bound
is assumed. The separate fixed-graph field difference remains distinct.
-/
import EulerLean.Patch.RadialExteriorMonomialDifference

noncomputable section
namespace EulerLean.Patch.RadialExteriorSeriesDifference
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerNormalRemainder
open WienerProjections WienerLogSeries WienerLogDifference RadialExteriorMonomial RadialExteriorMonomialBounds
open RadialExteriorSeries RadialExteriorSeriesChange FourierReconstruction
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

theorem chart_series_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    (c:ℕ→ℂ) (hc:Summable (fun n=>(2:ℝ)^(n+1)*‖c (n+1)‖)):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let F:=WienerAreaChartGeometry.radialCoefficients hρ0 h
    let D:=wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
      (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖
    (∀m,Summable (fun n=>‖(normalCoefficients (c (n+1)) f (n+1)-normalCoefficients (c (n+1)) F (n+1)) m‖)) ∧
    Summable (fun m=>weight ρ 1 m*‖(forcingCoefficients c f-forcingCoefficients c F) m‖) ∧
    wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c F)≤
      (32*boundConstant)*(∑'n,(2:ℝ)^(n+1)*‖c (n+1)‖)*D := by
  dsimp only
  let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
  let F:=WienerAreaChartGeometry.radialCoefficients hρ0 h
  let D:=wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
    (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖
  let A (n:ℕ):ℤ→ℂ:=normalCoefficients (c (n+1)) f (n+1)-normalCoefficients (c (n+1)) F (n+1)
  let b (n:ℕ):ℝ:=((32*boundConstant)*D)*((2:ℝ)^(n+1)*‖c (n+1)‖)
  have hD:0≤D:=add_nonneg (wienerNorm_nonneg _ _ _) (mul_nonneg
    (add_nonneg (wienerNorm_nonneg _ _ _) (wienerNorm_nonneg _ _ _)) (norm_nonneg _))
  have hA (n:ℕ):=RadialExteriorMonomialDifference.chart_normal_difference hρ0 hρ g h hg hh
    hgl hhl hgr hhr hg2 hh2 (c (n+1)) (Nat.succ_pos n)
  have hb:Summable b:=hc.mul_left _
  have hbound (n:ℕ):wienerNorm ρ 1 (A n)≤b n:=by
    have he:=majorant_identity (n+1) (c (n+1)) D
    have hPoly:0≤(((n+1:ℕ):ℝ)+2)^2*(3/2:ℝ)^(n+1)*‖c (n+1)‖*D:=by positivity
    apply (hA n).2.trans
    calc
      _ ≤ 32*(66*(((n+1:ℕ):ℝ)+2)^2*(3/2:ℝ)^(n+1)*‖c (n+1)‖*D):=by
        change 2048*(((n+1:ℕ):ℝ)+2)^2*(3/2:ℝ)^(n+1)*‖c (n+1)‖*D≤_
        have hh:=mul_le_mul_of_nonneg_right (show (2048:ℝ)≤32*66 by norm_num) hPoly
        convert! hh using 1 <;> ring
      _ = 32*(changeWeight (n+1)*((2:ℝ)^(n+1)*‖c (n+1)‖)*D):=congrArg (fun x:ℝ=>32*x) he
      _ ≤ 32*(boundConstant*((2:ℝ)^(n+1)*‖c (n+1)‖)*D):=by gcongr; exact changeWeight_le (n+1)
      _ = _:=by dsimp only [b]; ring
  have hnorm:Summable (fun n=>wienerNorm ρ 1 (A n)):=
    hb.of_nonneg_of_le (fun _=>wienerNorm_nonneg _ _ _) hbound
  have hrows (m:ℤ):Summable (fun n=>‖A n m‖):=by
    apply hnorm.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    have hw:=(hA n).1.le_tsum m (fun j _=>mul_nonneg (weight_pos ρ 1 j).le (norm_nonneg _))
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ0 1 m)).trans hw
  have hFirst:=RadialExteriorSeries.chart_series_bound hρ0 hρ g hg hgl hgr hg2 c hc
  have hSecond:=RadialExteriorSeries.chart_series_bound hρ0 hρ h hh hhl hhr hh2 c hc
  obtain ⟨G,hG,hGn,hGe⟩:=coefficient_series (weight ρ 1) (weight_pos ρ 1) A (fun n=>(hA n).1) b hb hbound
  have heq:G=forcingCoefficients c f-forcingCoefficients c F:=by
    funext m
    rw [(hGe m).2]
    exact (hFirst.1 m).of_norm.tsum_sub (hSecond.1 m).of_norm
  rw [heq] at hG hGn
  refine ⟨hrows,hG,?_⟩
  change wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c F)≤∑'n,b n at hGn
  have he:(∑'n,b n)=((32*boundConstant)*D)*(∑'n,(2:ℝ)^(n+1)*‖c (n+1)‖):=hc.tsum_mul_left _
  exact hGn.trans_eq (he.trans (by ring))

theorem actual_source_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let c:=ExteriorTaylorCoefficients.normalizedCoefficient η V b
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let F:=WienerAreaChartGeometry.radialCoefficients hρ0 h
    Summable (fun m=>weight ρ 1 m*‖(forcingCoefficients c f-forcingCoefficients c F) m‖) ∧
    wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c F)≤
      (128*boundConstant)*A*η^2*(wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
        (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖) := by
  dsimp only
  have hC:=ExteriorTaylorCoefficients.normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hs:=chart_series_difference hρ0 hρ g h hg hh hgl hhl hgr hhr hg2 hh2 _ hC.1
  refine ⟨hs.2.1,hs.2.2.trans ?_⟩
  have hp:0≤wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
      (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖:=by
    exact add_nonneg (wienerNorm_nonneg _ _ _) (mul_nonneg
      (add_nonneg (wienerNorm_nonneg _ _ _) (wienerNorm_nonneg _ _ _)) (norm_nonneg _))
  have hb:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC.2 (mul_nonneg (by norm_num : (0:ℝ)≤32) boundConstant_pos.le)) hp
  exact hb.trans_eq (by ring)

theorem actual_fourier_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let F:=WienerAreaChartGeometry.radialCoefficients hρ0 h
    let E:=fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b f θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b F θ:ℂ))
    Summable (fun m=>weight ρ 1 m*‖E m‖) ∧
    wienerNorm ρ 1 E≤(128*boundConstant)*A*η^2*
      (wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
        (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖) := by
  dsimp only
  have he:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR)
  have heh:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ h hh hhl hhr hh2
    hS hV hdiv hcurl hR hball hA hη hηR)
  rw [he,heh]
  exact actual_source_difference hρ0 hρ g h hg hh hgl hhl hgr hhr hg2 hh2 hS hV hdiv hcurl hR hball hA hη hηR


theorem actual_change_difference {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let E:Space ℤ→ℤ→ℂ:=fun v=>
      fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
        (WienerAreaChartGeometry.radialCoefficients hρ0 v) θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ))
    Summable (fun m=>weight ρ 1 m*‖(E g-E h) m‖) ∧
    wienerNorm ρ 1 (E g-E h)≤(128*boundConstant)*A*η^2*
      (wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
        (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖) := by
  dsimp only
  have he:(fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
        (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ)))-
      (fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
        (WienerAreaChartGeometry.radialCoefficients hρ0 h) θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ)))=
      fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
        (WienerAreaChartGeometry.radialCoefficients hρ0 g) θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
        (WienerAreaChartGeometry.radialCoefficients hρ0 h) θ:ℂ)):=by abel
  rw [he]
  exact actual_fourier_difference hρ0 hρ g h hg hh hgl hhl hgr hhr hg2 hh2
    hS hV hdiv hcurl hR hball hA hη hηR

end EulerLean.Patch.RadialExteriorSeriesDifference
