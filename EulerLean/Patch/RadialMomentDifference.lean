/-
Actual moment-coefficient differences, source PDF85-86.
The genuine constant-normalized Haar integral and actual real radial
powers give the factor2/(n+2). The elementary power-difference estimate
then cancels n+2 and bounds |Delta Cn| by4*2^n times the actual radius
difference. The SAME chart's proved W1 difference discharges this input.
No assigned moment derivative, mean expansion or graph Lipschitz oracle
is assumed. Infinite mean summation and coupled ODE regularity are separate.
-/
import EulerLean.Patch.RadialMeanCenterLipschitz
import EulerLean.Patch.WienerAreaChartDifference
import EulerLean.Patch.WienerTimeFourierLimit

noncomputable section
namespace EulerLean.Patch.RadialMomentDifference
open Set MeasureTheory Metric FourierReconstruction FourierRadialConstraints RadialMonomialMean
open RadialSeriesMean RadialExteriorOperator CircularMultiplier
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle:Measure 𝕋)

theorem angularPower_real {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hr : ∀ m,f (-m)=star (f m)) (n : ℕ) (θ : 𝕋) :
    angularPower f n θ=((radius f θ)^(n+2):ℝ) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [angularPower,ContinuousMap.coe_mk,radius_coe,← profile_complex hf hr t,Complex.ofReal_pow]

theorem moment_difference {f g : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖))
    (hg : Summable (fun m => ‖g m‖)) (hfr : ∀ m,f (-m)=star (f m)) (hgr : ∀ m,g (-m)=star (g m))
    (hfs : (∑' m,‖f m‖)<1) (hgs : (∑' m,‖g m‖)<1) {D : ℝ} (hD : 0≤D)
    (hdelta : ∀ θ:𝕋,|radius f θ-radius g θ|≤D) (n : ℕ) :
    ‖momentCoefficient f n-momentCoefficient g n‖≤4*(2:ℝ)^n*D := by
  have hpower (θ : 𝕋) : ‖angularPower f n θ-angularPower g n θ‖≤D*(n+2)*(2:ℝ)^(n+1) := by
    rw [angularPower_real hf hfr n θ,angularPower_real hg hgr n θ,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    have hff := radius_bounds hf hfs θ
    have hgg := radius_bounds hg hgs θ
    have hmax : max |radius f θ| |radius g θ|≤2 := by
      rw [abs_of_pos hff.1,abs_of_pos hgg.1]
      exact max_le hff.2.le hgg.2.le
    have hh := abs_pow_sub_pow_le (a := radius f θ) (b := radius g θ) (n+2)
    have hn : n+2-1=n+1 := by omega
    rw [hn,Nat.cast_add,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hdelta θ) (by positivity))
      (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (mul_nonneg hD (by positivity)))
  have hA := integrable_continuous (angularPower f n)
  have hB := integrable_continuous (angularPower g n)
  have hiA := hA.fourier_smul (-(n:ℤ))
  have hiB := hB.fourier_smul (-(n:ℤ))
  have hcoef : ‖fourierCoeff (angularPower f n) (n:ℤ)-fourierCoeff (angularPower g n) (n:ℤ)‖≤
      D*(n+2)*(2:ℝ)^(n+1) := by
    simp only [fourierCoeff]
    rw [← integral_sub hiA hiB]
    have hb (θ : 𝕋) : ‖fourier (-(n:ℤ)) θ • angularPower f n θ-
        fourier (-(n:ℤ)) θ • angularPower g n θ‖≤D*(n+2)*(2:ℝ)^(n+1) := by
      rw [← smul_sub,norm_smul]
      simpa only [fourier_apply,Circle.norm_coe,one_mul] using hpower θ
    simpa using
      norm_integral_le_of_norm_le_const (μ := Haar) (Filter.Eventually.of_forall hb)
  have hn : (0:ℝ)<n+2 := by positivity
  rw [momentCoefficient,momentCoefficient,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ)≤2/(n+2))]
  exact (mul_le_mul_of_nonneg_left hcoef (by positivity : (0:ℝ)≤2/(n+2))).trans_eq (by
    field_simp
    ring)

theorem chart_moment_difference {ρ : ℝ} (hρ : 0≤ρ) (g h : WeightedWienerSpace.Space ℤ)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    (n : ℕ) : ‖momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ g) n-
      momentCoefficient (WienerAreaChartGeometry.radialCoefficients hρ h) n‖≤12*(2:ℝ)^n*‖g-h‖ := by
  have hdata (v : WeightedWienerSpace.Space ℤ) (hv : ‖v‖≤1/64) :
      Summable (fun m => ‖WienerAreaChartGeometry.radialCoefficients hρ v m‖) ∧
        (∑' m,‖WienerAreaChartGeometry.radialCoefficients hρ v m‖)<1 := by
    have hc := WienerAreaChart.coordinate_spec hρ v hv
    exact ⟨WienerRadialChart.coefficient_summability hρ _,WienerRadialChart.coefficient_sum_small hρ _
      (by linarith only [hc.1,hv])⟩
  have hgD := hdata g hg
  have hhD := hdata h hh
  have hd := WienerAreaChartDifference.radial_difference_first_order hρ g h hg hh
  have hd0 := (CircularLogSeriesVelocity.summability_of_weighted hρ hd.1).1
  have hnorm (θ : 𝕋) : |radius (WienerAreaChartGeometry.radialCoefficients hρ g) θ-
      radius (WienerAreaChartGeometry.radialCoefficients hρ h) θ|≤3*‖g-h‖ := by
    have hs := FourierReconstruction.norm_apply_le hd0 θ
    rw [WienerTimeFourierLimit.reconstruct_sub hgD.1 hhD.1,ContinuousMap.sub_apply] at hs
    have hr := Complex.abs_re_le_norm (reconstruct (WienerAreaChartGeometry.radialCoefficients hρ g) θ-
      reconstruct (WienerAreaChartGeometry.radialCoefficients hρ h) θ)
    have hsum : (∑' m,‖(WienerAreaChartGeometry.radialCoefficients hρ g-
        WienerAreaChartGeometry.radialCoefficients hρ h) m‖)≤
        wienerNorm ρ 1 (WienerAreaChartGeometry.radialCoefficients hρ g-
          WienerAreaChartGeometry.radialCoefficients hρ h) :=
      Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (norm_nonneg _)
        (WienerProjections.one_le_weight hρ 1 m)) hd0 hd.1
    simp only [radius,ContinuousMap.coe_mk,add_sub_add_left_eq_sub]
    exact (hr.trans hs).trans (hsum.trans hd.2)
  exact (moment_difference hgD.1 hhD.1 (WienerAreaChartGeometry.radial_reality hρ g hg hgr)
    (WienerAreaChartGeometry.radial_reality hρ h hh hhr) hgD.2 hhD.2 (by positivity) hnorm n).trans_eq (by ring)

end EulerLean.Patch.RadialMomentDifference
