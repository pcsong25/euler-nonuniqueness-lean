/-
Actual positive monomial moments after subtracting the disk, source PDF85.
The literal angular-power Fourier coefficient is compared with the disk
through the true real-power mean-value estimate and normalized Haar integral.
Genuine tested L1 precedes the Fourier coefficient comparison. For n>=1,
C_n(0)=0 supplies the missing small-graph factor, giving
|C_n(f)|<=2*E1*(1+E1)^(n+1) from the ACTUAL weighted coefficient norm.

For E1<=1/16 and rho<=1/4 the shifted moment has bound6*(3/2)^n*E1.
This retains the strict3/2<2 Cauchy summation gap needed by the actual
exterior-minus-disk operator. It is a static prerequisite, without an
assigned moment bound, transport, contour equation or uniform evolution.
-/
import EulerLean.Patch.RadialMomentDifference
import EulerLean.Patch.RadialExteriorMonomialBounds
import EulerLean.Patch.WienerExteriorGalerkinLipschitz
import EulerLean.Patch.DiskExteriorMean

noncomputable section
namespace EulerLean.Patch.RadialExteriorMomentSmall
open Set MeasureTheory Metric FourierReconstruction RadialMomentDifference
open FourierRadialConstraints RadialMonomialMean RadialSeriesMean RadialExteriorOperator CircularMultiplier
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

theorem moment_difference_radius {f g:ℤ→ℂ} (hf:Summable (fun m=>‖f m‖))
    (hg:Summable (fun m=>‖g m‖)) (hfr:∀m,f (-m)=star (f m)) (hgr:∀m,g (-m)=star (g m))
    (hfs:(∑'m,‖f m‖)<1) (hgs:(∑'m,‖g m‖)<1) {B D:ℝ} (hD:0≤D)
    (hRf:∀θ:𝕋,radius f θ≤B) (hRg:∀θ:𝕋,radius g θ≤B)
    (hDiff:∀θ:𝕋,|radius f θ-radius g θ|≤D) (n:ℕ):
    ‖momentCoefficient f n-momentCoefficient g n‖≤2*D*B^(n+1) := by
  have hp (θ:𝕋):‖angularPower f n θ-angularPower g n θ‖≤D*(n+2)*B^(n+1):=by
    rw [angularPower_real hf hfr n θ,angularPower_real hg hgr n θ,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    have hmax:max |radius f θ| |radius g θ|≤B:=by
      rw [abs_of_pos (radius_bounds hf hfs θ).1,abs_of_pos (radius_bounds hg hgs θ).1]
      exact max_le (hRf θ) (hRg θ)
    have hh:=abs_pow_sub_pow_le (radius f θ) (radius g θ) (n+2)
    rw [show n+2-1=n+1 by omega,Nat.cast_add,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hDiff θ) (by positivity))
      (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (mul_nonneg hD (by positivity)))
  have hcoef:‖fourierCoeff (angularPower f n) (n:ℤ)-fourierCoeff (angularPower g n) (n:ℤ)‖≤
      D*(n+2)*B^(n+1):=
    WienerExteriorGalerkinLipschitz.fourier_difference_bound
      (integrable_continuous (angularPower f n)) (integrable_continuous (angularPower g n)) hp (n:ℤ)
  rw [momentCoefficient,momentCoefficient,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ)≤2/(n+2))]
  exact (mul_le_mul_of_nonneg_left hcoef (by positivity : (0:ℝ)≤2/(n+2))).trans_eq (by
    field_simp)

theorem moment_bound_from_disk {ρ:ℝ} (hρ:0≤ρ) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hfr:∀m,f (-m)=star (f m))
    (hs:(∑'m,‖f m‖)<1) {n:ℕ} (hn:0<n):
    ‖momentCoefficient f n‖≤2*wienerNorm ρ 1 f*(1+wienerNorm ρ 1 f)^(n+1) := by
  have hplain:=(CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  have hE:0≤wienerNorm ρ 1 f:=RadialExteriorMonomialBounds.wienerNorm_nonneg _ _ _
  have hz:reconstruct (0:ℤ→ℂ)=0:=by
    unfold reconstruct
    simp only [Pi.zero_apply,zero_smul,tsum_zero]
  have hr0 (θ:𝕋):radius (0:ℤ→ℂ) θ=1:=by
    simp only [radius,ContinuousMap.coe_mk,hz,ContinuousMap.zero_apply,Complex.zero_re,add_zero]
  have hnorm (θ:𝕋):‖reconstruct f θ‖≤wienerNorm ρ 1 f:=
    RadialNormalGraphLipschitz.norm_reconstruct_le hρ hf θ
  have hRf (θ:𝕋):radius f θ≤1+wienerNorm ρ 1 f:=by
    have hh:=(Complex.re_le_norm (reconstruct f θ)).trans (hnorm θ)
    change 1+(reconstruct f θ).re≤_
    linarith only [hh]
  have hDiff (θ:𝕋):|radius f θ-radius (0:ℤ→ℂ) θ|≤wienerNorm ρ 1 f:=by
    rw [hr0]
    change |1+(reconstruct f θ).re-1|≤_
    simp only [add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans (hnorm θ)
  have hh:=moment_difference_radius hplain (by simp) hfr (by simp) hs (by simp)
    hE hRf (fun θ=>by rw [hr0]; linarith only [hE]) hDiff n
  simpa only [DiskExteriorMean.momentCoefficient_zero,if_neg hn.ne',sub_zero] using hh

theorem moment_weighted_bound {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)) (hfr:∀m,f (-m)=star (f m))
    (hs:(∑'m,‖f m‖)<1) (hsmall:wienerNorm ρ 1 f≤1/16) {n:ℕ} (hn:0<n):
    ‖momentCoefficient f n‖*weight ρ 1 (-1)≤6*(3/2:ℝ)^n*wienerNorm ρ 1 f := by
  have hE:0≤wienerNorm ρ 1 f:=RadialExteriorMonomialBounds.wienerNorm_nonneg _ _ _
  have hMom:=moment_bound_from_disk hρ0 hf hfr hs hn
  have hExp:=RadialExteriorMonomialBounds.exponential_quarter hρ
  have hPower:(1+wienerNorm ρ 1 f)^n≤(3/2:ℝ)^n:=
    pow_le_pow_left₀ (by positivity) (by linarith only [hsmall]) n
  have hBound:4*(1+wienerNorm ρ 1 f)*Real.exp ρ≤6:=by
    have hh:=mul_le_mul (show (1:ℝ)+wienerNorm ρ 1 f≤17/16 by linarith only [hsmall])
      hExp (Real.exp_pos _).le (by norm_num : (0:ℝ)≤17/16)
    nlinarith only [hh]
  have hw:weight ρ 1 (-1)=2*Real.exp ρ:=by norm_num [weight]
  calc
    _ ≤ (2*wienerNorm ρ 1 f*(1+wienerNorm ρ 1 f)^(n+1))*(2*Real.exp ρ):=by
      rw [hw]
      exact mul_le_mul_of_nonneg_right hMom (by positivity)
    _ = (4*(1+wienerNorm ρ 1 f)*Real.exp ρ)*wienerNorm ρ 1 f*(1+wienerNorm ρ 1 f)^n:=by
      rw [pow_succ]
      ring
    _ ≤ (6*wienerNorm ρ 1 f)*(3/2:ℝ)^n:=by gcongr
    _ = _:=by ring

end EulerLean.Patch.RadialExteriorMomentSmall
