/-
Actual nonlinear residual estimates for the positive correction, PDF87.
The original reduced self array and literal high exterior-minus-disk
array are genuinely weighted-summable BEFORE their sum is bounded.
Adding the true circular inverse of any genuinely summable derivative
row d costs at most4*||d||_1; no assigned residual estimate is input.
The source application takes d to be the actual MaterialDiskForcingTime
coefficient derivative, whose summability and eta^4 bound are proved there.

The SAME actual disk Fourier forcing defines z=g+Linv*f. Its proven
norm gives both G1<=Q1+C*eta^2 and G2<=Q2+C*eta^2, and the actual residual
bound is transferred to those Q quantities. Only G1-smallness is needed;
there is no G2-smallness, time-derivative, AC, energy or lifetime claim.
No arbitrary forcing-value certificate or alternate graph is introduced.
-/
import EulerLean.Patch.WienerActualForcingCorrection

noncomputable section
namespace EulerLean.Patch.WienerActualResidualBounds
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerLogDifference WienerNormalRemainder RadialNormalRemainder RadialExteriorMonomialBounds

section Source
variable {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4)
variable (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
variable (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
variable {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
variable (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
variable (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
variable {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
variable (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4)
include hρmax hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR

theorem residual_bound (ε:ℝ):
    Summable (fun m=>weight ρ 1 m*‖WienerActualForcingCorrection.residual hρ η ε V b g m‖) ∧
    wienerNorm ρ 1 (WienerActualForcingCorrection.residual hρ η ε V b g)≤
      2048*|ε| *phase ρ^2*‖g‖*wienerNorm ρ 2 (coefficients (weight ρ 1) g)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hN:=ChartAreaNormalRemainder.reduced_bound hρ ε g hg hgl hg2
  have hE:=WienerActualForcingCorrection.change_bound hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR
  have hs:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hN.1 hE.1
  exact ⟨hs.1,hs.2.trans (add_le_add hN.2 hE.2)⟩

theorem corrected_bound {ε:ℝ} (hε:ε^2=1) {d:ℤ→ℂ}
    (hd:Summable (fun m=>weight ρ 1 m*‖d m‖)):
    Summable (fun m=>weight ρ 1 m*‖(WienerActualForcingCorrection.residual hρ η ε V b g+inverse ε d) m‖) ∧
    wienerNorm ρ 1 (WienerActualForcingCorrection.residual hρ η ε V b g+inverse ε d)≤
      2048*|ε| *phase ρ^2*‖g‖*wienerNorm ρ 2 (coefficients (weight ρ 1) g)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) g)+
      4*wienerNorm ρ 1 d := by
  have hB:=residual_bound hρ hρmax g hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR ε
  have hI:=inverse_gain hε d hd
  have hInv:wienerNorm ρ 1 (inverse ε d)≤4*wienerNorm ρ 1 d:=by
    linarith only [hI.2.2,wienerNorm_nonneg ρ 2 (inverse ε d)]
  have hs:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hB.1 hI.1
  exact ⟨hs.1,hs.2.trans (add_le_add hB.2 hInv)⟩

omit hg hgl hgr in
theorem actual_state_bounds {ε:ℝ} (hε:ε^2=1):
    let f:=WienerActualForcingCorrection.disk η V b
    let z:=CircularForcingCorrection.state ε (coefficients (weight ρ 1) g) f
    let F:ℝ:=(16*DiskForcingCoefficients.boundConstant)*A*η^2
    Summable (fun m=>weight ρ 1 m*‖z m‖) ∧ Summable (fun m=>weight ρ 2 m*‖z m‖) ∧
    ‖g‖≤wienerNorm ρ 1 z+F ∧ wienerNorm ρ 2 (coefficients (weight ρ 1) g)≤wienerNorm ρ 2 z+F ∧
    wienerNorm ρ 1 z+wienerNorm ρ 2 z≤‖g‖+wienerNorm ρ 2 (coefficients (weight ρ 1) g)+F := by
  dsimp only
  have hf:=DiskExteriorForcing.forcing_properties hS hV hdiv hcurl hR hball hA hη hηR hρmax
  have hb:=CircularForcingCorrection.weighted_bounds hε (coefficients (weight ρ 1) g)
    (WienerActualForcingCorrection.disk η V b) hg2 hf.1
  have hG:wienerNorm ρ 1 (coefficients (weight ρ 1) g)=‖g‖:=(WeightedWienerSpace.norm_eq_wienerNorm ρ 1 g).symm
  rw [hG] at hb
  have hF:4*wienerNorm ρ 1 (WienerActualForcingCorrection.disk η V b)≤
      (16*DiskForcingCoefficients.boundConstant)*A*η^2:=by
    have hh:=mul_le_mul_of_nonneg_left hf.2.1 (by norm_num : (0:ℝ)≤4)
    exact hh.trans_eq (by ring)
  exact ⟨hb.1,hb.2.1,hb.2.2.2.1.trans (add_le_add le_rfl hF),
    hb.2.2.2.2.trans (add_le_add le_rfl hF),hb.2.2.1.trans (add_le_add le_rfl hF)⟩


theorem corrected_bound_in_state {ε:ℝ} (hε:ε^2=1) {d:ℤ→ℂ}
    (hd:Summable (fun m=>weight ρ 1 m*‖d m‖)):
    let z:=CircularForcingCorrection.state ε (coefficients (weight ρ 1) g)
      (WienerActualForcingCorrection.disk η V b)
    let F:ℝ:=(16*DiskForcingCoefficients.boundConstant)*A*η^2
    Summable (fun m=>weight ρ 1 m*‖(WienerActualForcingCorrection.residual hρ η ε V b g+inverse ε d) m‖) ∧
    wienerNorm ρ 1 (WienerActualForcingCorrection.residual hρ η ε V b g+inverse ε d)≤
      2048*|ε| *phase ρ^2*(wienerNorm ρ 1 z+F)*(wienerNorm ρ 2 z+F)+
      (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*(wienerNorm ρ 2 z+F)+4*wienerNorm ρ 1 d := by
  dsimp only
  have hb:=corrected_bound hρ hρmax g hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR hε hd
  have hq:=actual_state_bounds hρmax g hg2 hS hV hdiv hcurl hR hball hA hη hηR hε
  have hA0:0≤A:=(norm_nonneg (ExteriorTaylorCoefficients.coefficient V b 1)).trans (by
    simpa only [Nat.zero_add,Nat.cast_zero,zero_add,one_mul,pow_zero,div_one] using
      ExteriorTaylorCoefficients.coefficient_bound hS hV hdiv hcurl hR hball hA 0)
  have hG2:=wienerNorm_nonneg ρ 2 (coefficients (weight ρ 1) g)
  have hN:=mul_le_mul hq.2.2.1 hq.2.2.2.1 hG2 ((norm_nonneg g).trans hq.2.2.1)
  have hScaled:=mul_le_mul_of_nonneg_left hN (by positivity : 0≤2048*|ε| *phase ρ^2)
  have hE:=mul_le_mul_of_nonneg_left hq.2.2.2.1
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4)
      RadialExteriorSeriesChange.boundConstant_pos.le) hA0) (sq_nonneg η))
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hh:=add_le_add (add_le_add hScaled hE) (le_refl (4*wienerNorm ρ 1 d))
  convert! hh using 1 <;> ring

end Source
end EulerLean.Patch.WienerActualResidualBounds
