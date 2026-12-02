/-
Actual material-centroid residual bounds for the positive correction,
source PDF87. The SAME provided contour path, its actual center equation
and the ORIGINAL weighted material-centroid identity are the proved
intermediate outputs of MaterialCoefficientPatchRepresentation. Local
joint smoothness and actual sphere bounds derive the spatial slice
certificates; no supplied coefficient estimate replaces those guards.

The true MaterialDiskForcingTime derivative gives genuine weighted
summability BEFORE the N+E+Linv(f') norm bound. In particular the time
term is eta^4 B along the ORIGINAL material centroid. Both the graph
estimate and the SAME actual corrected-state Q1/Q2 estimate are retained.
Only first-order graph smallness is assumed; no second-order smallness,
forcing-derivative oracle, energy law, lifetime or continuation is claimed.
-/
import EulerLean.Patch.WienerActualResidualBounds

noncomputable section
namespace EulerLean.Patch.WienerMaterialResidualBound
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E" => Space ℤ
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


variable (hg2:∀s∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A:ℝ} (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (B:ℝ→ℝ)
variable (hB:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤B τ)
include hρmax hT hη hε hg hc hsmall hReal hHigh hPe hcPe he hCD hMoment hg2
include hU hV hDiv hCurl hR hηR hTube hA B hB

theorem source_bounds {s:ℝ} (hs:s∈Ioo (0:ℝ) T):
    let d:=fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s
    let q:=WienerActualForcingCorrection.residual hρ.le η ε (V (η^2*s)) (c s) (g s)+inverse ε d
    let z:=CircularForcingCorrection.state ε (coefficients (weight ρ 1) (g s))
      (MaterialDiskForcingTime.forcing η V μ s)
    let F:ℝ:=(16*DiskForcingCoefficients.boundConstant)*A*η^2
    Summable (fun m=>weight ρ 1 m*‖q m‖) ∧
      wienerNorm ρ 1 q≤
        2048*|ε| *RadialNormalRemainder.phase ρ^2*‖g s‖*wienerNorm ρ 2 (coefficients (weight ρ 1) (g s))+
        (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) (g s))+
        (16*DiskForcingCoefficients.boundConstant)*η^4*B (η^2*s) ∧
      wienerNorm ρ 1 q≤
        2048*|ε| *RadialNormalRemainder.phase ρ^2*(wienerNorm ρ 1 z+F)*(wienerNorm ρ 2 z+F)+
        (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*(wienerNorm ρ 2 z+F)+
        (16*DiskForcingCoefficients.boundConstant)*η^4*B (η^2*s) ∧
      ‖g s‖≤wienerNorm ρ 1 z+F ∧
      wienerNorm ρ 2 (coefficients (weight ρ 1) (g s))≤wienerNorm ρ 2 z+F := by
  dsimp only
  have hJets:=MaterialDiskForcingTime.source_derivative_bound hρ hT hη hg hc hsmall hReal hHigh
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hR hηR hρmax hTube hA B hB
  have hd:=(hJets s hs).2.1
  have hdp:4*wienerNorm ρ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤
      (16*DiskForcingCoefficients.boundConstant)*η^4*B (η^2*s):=by
    have hh:=mul_le_mul_of_nonneg_left (hJets s hs).2.2 (by norm_num : (0:ℝ)≤4)
    exact hh.trans_eq (by ring)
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
  have hsm:‖g s‖≤1/64:=(hsmall s (Ioo_subset_Icc_self hs)).trans (by norm_num)
  have hD:=hVs.differentiableOn (by simp)
  have hB0:=WienerActualResidualBounds.corrected_bound hρ.le hρmax (g s) hsm
    (hHigh s (Ioo_subset_Icc_self hs)) (hReal s (Ioo_subset_Icc_self hs)) (hg2 s hs)
    hS hD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
    hR hball hBound hη hηR hε hd
  have hB1:=WienerActualResidualBounds.corrected_bound_in_state hρ.le hρmax (g s) hsm
    (hHigh s (Ioo_subset_Icc_self hs)) (hReal s (Ioo_subset_Icc_self hs)) (hg2 s hs)
    hS hD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
    hR hball hBound hη hηR hε hd
  have hQ:=WienerActualResidualBounds.actual_state_bounds hρmax (g s) (hg2 s hs)
    hS hD (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
    hR hball hBound hη hηR hε
  have hf:MaterialDiskForcingTime.forcing η V μ s=WienerActualForcingCorrection.disk η (V (η^2*s)) (c s):=by
    exact MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self hs)
  rw [hf]
  exact ⟨hB0.1,hB0.2.trans (by linarith only [hdp]),
    hB1.2.trans (by linarith only [hdp]),hQ.2.2.1,hQ.2.2.2.1⟩

end Source
end EulerLean.Patch.WienerMaterialResidualBound
