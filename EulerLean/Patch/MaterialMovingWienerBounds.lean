/-
Actual moving-strip point bounds below a genuine available analytic radius,
source PDF87. The SAME material corrected state and residual are retained.
The analytic gap derives order-two summability from the available order-one
state; radius compatibility identifies the physical arrays. Actual smooth
spatial slices and the original-centroid material derivative give the disk
and forcing-derivative estimates. No higher-order bound, time-integrability,
energy law or uniform continuation certificate is an input or conclusion.
-/
import EulerLean.Patch.WienerCorrectedRadiusCompatibility
import EulerLean.Patch.WienerDerivativeGain
import EulerLean.Patch.WienerActualResidualBounds

noncomputable section
namespace EulerLean.Patch.MaterialMovingWienerBounds
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerRadiusRestriction
open WienerLogDifference RadialExteriorMonomialBounds
open scoped Topology
local notation "E"=>Space ℤ

def graphCap (βmax ρ:ℝ):ℝ:=WienerDerivativeGain.gainConstant βmax ρ/1024

def stateCap (βmax ρ A η:ℝ):ℝ:=1/1024+graphCap βmax ρ+
  (16*DiskForcingCoefficients.boundConstant)*A*η^2

def remainderCap (βmax ρ A M η:ℝ):ℝ:=
  2048*RadialNormalRemainder.phase 1^2*(1/1024)*graphCap βmax ρ+
  (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*graphCap βmax ρ+
  (16*DiskForcingCoefficients.boundConstant)*η^4*M

theorem analytic_gap {β βmax ρ:ℝ} (hβ:β≤βmax) (hgap:βmax<ρ) (g:E) (hg:‖g‖≤1/1024):
    Summable (fun m=>weight β 2 m*‖coefficients (weight ρ 1) g m‖) ∧
    wienerNorm β 2 (coefficients (weight ρ 1) g)≤graphCap βmax ρ:=by
  have hG:=WienerDerivativeGain.output_weighted_summability hgap 1 g
  have hb (m:ℤ):weight β 2 m*‖coefficients (weight ρ 1) g m‖≤
      weight βmax 2 m*‖coefficients (weight ρ 1) g m‖:=
    mul_le_mul_of_nonneg_right (weight_mono hβ 2 m) (norm_nonneg _)
  have hs:=hG.1.of_nonneg_of_le (fun m=>mul_nonneg (weight_pos β 2 m).le (norm_nonneg _)) hb
  refine ⟨hs,(Summable.tsum_le_tsum hb hs hG.1).trans (hG.2.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_left hg (WienerDerivativeGain.gainConstant_pos hgap).le).trans_eq (by
    dsimp only [graphCap]; ring)

section Source
variable {ρ η T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0≤T) (hη:0<η) {ε:ℝ} (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))


variable {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hρ hρmax hT hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment
include hU hV hDiv hCurl hR hηR hA0 hTube hA hMat

theorem source_bounds {β βmax:ℝ} (hβ:0≤β) (hβmax:β≤βmax) (hgap:βmax<ρ)
    {s:ℝ} (hs:s∈Ioo (0:ℝ) T):
    let z:=MaterialCorrectedDynamics.state ρ η ε g V μ s
    let q:=MaterialCorrectedDynamics.remainder hρ.le η ε g c V μ s
    Summable (fun m=>weight β 1 m*‖z m‖) ∧
    Summable (fun m=>weight β 2 m*‖z m‖) ∧
    Summable (fun m=>weight β 1 m*‖q m‖) ∧
    wienerNorm β 1 z≤stateCap βmax ρ A η ∧
    wienerNorm β 2 z≤stateCap βmax ρ A η ∧
    wienerNorm β 1 q≤remainderCap βmax ρ A M η:=by
  dsimp only
  have hrs:β≤ρ:=hβmax.trans hgap.le
  have hβquarter:β≤1/4:=hrs.trans hρmax
  let gb:E:=radiusOperator hrs 1 (g s)
  have hgb:‖gb‖≤1/1024:=
    (WienerChartRadiusCompatibility.norm_radius_le hrs (g s)).trans (hsmall s (Ioo_subset_Icc_self hs))
  have hgb64:‖gb‖≤1/64:=hgb.trans (by norm_num)
  have hgr:=WienerChartRadiusCompatibility.preserves_reality hrs (g s) (hReal s (Ioo_subset_Icc_self hs))
  have hgh:=WienerChartRadiusCompatibility.preserves_high hrs (g s) (hHigh s (Ioo_subset_Icc_self hs))
  have hG:=analytic_gap hβmax hgap (g s) (hsmall s (Ioo_subset_Icc_self hs))
  have hgc:coefficients (weight β 1) gb=coefficients (weight ρ 1) (g s):=
    physical_coefficients_radiusOperator hrs 1 (g s)
  have hg2:Summable (fun m=>weight β 2 m*‖coefficients (weight β 1) gb m‖):=by rw [hgc]; exact hG.1
  have hGbound:wienerNorm β 2 (coefficients (weight β 1) gb)≤graphCap βmax ρ:=by rw [hgc]; exact hG.2
  have hJets:=MaterialDiskForcingTime.source_derivative_bound hρ hT hη hg hc hsmall hReal hHigh
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hβquarter hTube hA (fun _=>M) hMat
  have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
    ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
  have hMom:=hMoment (η^2*s) (Ioo_subset_Icc_self ht)
  have hb:MaterialDiskForcingTime.firstMoment μ (η^2*s)=c s:=by
    simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using hMom.2
  let S:Set Plane:=(fun x:Plane=>(η^2*s,x)) ⁻¹' U
  have hS:IsOpen S:=hU.preimage (continuous_const.prodMk continuous_id)
  have hVs:ContDiffOn ℝ (⊤:ℕ∞) (V (η^2*s)) S:=hV.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx=>hx)
  have hball:Metric.closedBall (c s) R⊆S:=by
    intro x hx
    have hz:x-c s∈Metric.closedBall (0:Plane) R:=by
      simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hx
    change (η^2*s,x)∈U
    simpa only [hb,add_sub_cancel] using hTube (η^2*s) ht (x-c s) hz
  have hBound:∀x∈Metric.sphere (c s) R,‖fderiv ℝ (V (η^2*s)) x‖≤A:=by
    intro x hx
    have hz:x-c s∈Metric.sphere (0:Plane) R:=by
      simpa only [Metric.mem_sphere,dist_zero_right,dist_eq_norm,sub_zero] using hx
    simpa only [hb,add_sub_cancel] using hA (η^2*s) ht (x-c s) hz
  have hD:=hVs.differentiableOn (by simp)
  have hQ:=WienerActualResidualBounds.actual_state_bounds hβquarter gb hg2
    hS hD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
    hR hball hBound hη hηR hε
  have hq:=WienerActualResidualBounds.corrected_bound hβ hβquarter gb hgb64 hgh hgr hg2
    hS hD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
    hR hball hBound hη hηR hε (hJets s hs).2.1
  have hf:MaterialDiskForcingTime.forcing η V μ s=WienerActualForcingCorrection.disk η (V (η^2*s)) (c s):=
    MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self hs)
  have hz:CircularForcingCorrection.state ε (coefficients (weight β 1) gb)
      (WienerActualForcingCorrection.disk η (V (η^2*s)) (c s))=
      MaterialCorrectedDynamics.state ρ η ε g V μ s:=by
    rw [hgc,←hf]; rfl
  have hqeq:WienerActualForcingCorrection.residual hβ η ε (V (η^2*s)) (c s) gb+
      inverse ε (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)=
      MaterialCorrectedDynamics.remainder hρ.le η ε g c V μ s:=by
    exact WienerCorrectedRadiusCompatibility.corrected_residual hβ hρ.le hrs η ε (V (η^2*s))
      (c s) (g s) ((hsmall s (Ioo_subset_Icc_self hs)).trans (by norm_num)) _
  dsimp only at hQ
  rw [hz] at hQ
  rw [hqeq] at hq
  have hZ:wienerNorm β 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)+
      wienerNorm β 2 (MaterialCorrectedDynamics.state ρ η ε g V μ s)≤stateCap βmax ρ A η:=by
    exact hQ.2.2.2.2.trans (add_le_add (add_le_add hgb hGbound) le_rfl)
  have hAbs:|ε|=1:=by nlinarith only [sq_abs ε,hε,abs_nonneg ε]
  have hPhase:RadialNormalRemainder.phase β≤RadialNormalRemainder.phase 1:=by
    unfold RadialNormalRemainder.phase
    have hh:Real.exp β≤Real.exp 1:=Real.exp_le_exp.mpr (by linarith only [hβquarter])
    linarith only [hh]
  have hP:RadialNormalRemainder.phase β^2≤RadialNormalRemainder.phase 1^2:=
    pow_le_pow_left₀ ((RadialNormalRemainder.phase_one_le β).trans' zero_le_one) hPhase 2
  have hGraph0:0≤graphCap βmax ρ:=(wienerNorm_nonneg β 2 _).trans hGbound
  have hSelf:2048*|ε| *RadialNormalRemainder.phase β^2*‖gb‖*
      wienerNorm β 2 (coefficients (weight β 1) gb)≤
      2048*RadialNormalRemainder.phase 1^2*(1/1024)*graphCap βmax ρ:=by
    rw [hAbs]
    exact mul_le_mul (mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤2048))
      hgb (norm_nonneg _) (by positivity)) hGbound (wienerNorm_nonneg _ _ _) (by positivity)
  have hExterior:=mul_le_mul_of_nonneg_left hGbound
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4)
      RadialExteriorSeriesChange.boundConstant_pos.le) hA0) (sq_nonneg η))
  have hTime:=mul_le_mul_of_nonneg_left (hJets s hs).2.2 (by norm_num : (0:ℝ)≤4)
  refine ⟨hQ.1,hQ.2.1,hq.1,?_,?_,hq.2.trans ?_⟩
  · linarith only [hZ,wienerNorm_nonneg β 2 (MaterialCorrectedDynamics.state ρ η ε g V μ s)]
  · linarith only [hZ,wienerNorm_nonneg β 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)]
  · dsimp only [remainderCap]
    nlinarith only [hSelf,hExterior,hTime]

end Source
end EulerLean.Patch.MaterialMovingWienerBounds
