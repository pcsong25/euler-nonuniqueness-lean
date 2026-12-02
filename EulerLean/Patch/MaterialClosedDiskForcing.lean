import EulerLean.Patch.MaterialCorrectedDynamics
import EulerLean.Patch.WienerEndpointExtension

/-!
# Sharp actual material disk forcing through BOTH closed endpoints

Source PDF87: only the original continuous center, genuinely integrable
first-moment identity, physical smooth extension and its actual closed
2eta agreement are needed for forcing-coefficient continuity. On the true
interior physical tube, actual spatial smoothness/divergence/curl and the
Jacobian bound on radiusR give the genuine static disk Fourier estimate.
Finite sums then extend continuously to both endpoints BEFORE positive
series summability and the sharp full norm bound are asserted there.

Thus for EVERY sigma<=1/4 the ORIGINAL material forcing has actual order1
summability and norm<=4*Cd*A*eta^2 on [0,T], including0 andT. No endpoint
exterior tube, endpoint contour jet, original source C1 centroid, graph
ODE, forcing norm, higher graph norm or material-Jacobian bound is supplied.

True inverse-gain summability and weighted addition then give the actual
positive corrected state norm<=||g||+16*Cd*A*eta^2. A zero initial graph
specialization derives its sharp initial O(eta^2) bound. These are actual
source inputs for the later integrated bootstrap, not an assumed energy
law, uniform lifetime or completed source3.4 conclusion.
-/

noncomputable section
namespace EulerLean.Patch.MaterialClosedDiskForcing
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {η T:ℝ} (hT:0<T) (hη:0<η) {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hc:ContinuousOn c (Icc 0 T))
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A:ℝ} (hR:0<R) (hηR:η≤R/4)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
include hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA

theorem forcing_bound {σ:ℝ} (hσ:σ≤1/4):
    ∀s∈Icc (0:ℝ) T,
      Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
      wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  have hCont:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hInterior (s:ℝ) (hs:s∈Ioo (0:ℝ) T):
      Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
      wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
    have ht:η^2*s∈Ioo (0:ℝ) (η^2*T):=
      ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
    have hb:MaterialDiskForcingTime.firstMoment μ (η^2*s)=c s:=by
      simpa only [mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using
        (hMoment (η^2*s) (Ioo_subset_Icc_self ht)).2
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
    have hh:=DiskExteriorForcing.forcing_properties hS (hVs.differentiableOn (by simp))
      (fun x hx=>hDiv (η^2*s,x) hx) (fun x hx=>hCurl (η^2*s,x) hx)
      hR hball hBound hη hηR hσ
    rw [MaterialDiskForcingTime.forcing_eq_selected hη hMoment V (Ioo_subset_Icc_self hs)]
    exact ⟨hh.1,hh.2.1⟩
  exact WienerEndpointExtension.closed_summability_bound hT 1
    (MaterialDiskForcingTime.forcing η V μ) hCont
    (fun s hs=>(hInterior s hs).1) (fun s hs=>(hInterior s hs).2)

theorem state_bound {σ ε:ℝ} (hσ:σ≤1/4) (hε:ε^2=1) (g:ℝ→E):
    ∀s∈Icc (0:ℝ) T,
      Summable (fun m=>weight σ 1 m*‖MaterialCorrectedDynamics.state σ η ε g V μ s m‖) ∧
      wienerNorm σ 1 (MaterialCorrectedDynamics.state σ η ε g V μ s)≤
        ‖g s‖+(16*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  intro s hs
  have hf:=forcing_bound hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA hσ s hs
  have hi:=inverse_gain hε (MaterialDiskForcingTime.forcing η V μ s) hf.1
  have hInv:wienerNorm σ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
      4*wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s):=by
    linarith only [hi.2.2,RegularLogRemainderDifference.wienerNorm_nonneg σ 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))]
  have hSum:=WienerLogDifference.weighted_add (weight σ 1) (fun m=>(weight_pos σ 1 m).le)
    (coefficients (weight σ 1) (g s)) (inverse ε (MaterialDiskForcingTime.forcing η V μ s))
    (summable_coefficients (weight_pos σ 1) (g s)) hi.1
  refine ⟨hSum.1,hSum.2.trans ?_⟩
  have hScaled:=mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0:ℝ)≤4)
  have hNorm:wienerNorm σ 1 (coefficients (weight σ 1) (g s))=‖g s‖:=
    (norm_eq_wienerNorm σ 1 (g s)).symm
  change wienerNorm σ 1 (coefficients (weight σ 1) (g s))+
    wienerNorm σ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤_
  rw [hNorm]
  linarith only [hInv,hScaled]

theorem initial_state_bound {σ ε:ℝ} (hσ:σ≤1/4) (hε:ε^2=1) (g:ℝ→E) (hg0:g 0=0):
    Summable (fun m=>weight σ 1 m*‖MaterialCorrectedDynamics.state σ η ε g V μ 0 m‖) ∧
      wienerNorm σ 1 (MaterialCorrectedDynamics.state σ η ε g V μ 0)≤
        (16*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  simpa only [hg0,norm_zero,zero_add] using
    state_bound hT hη hc hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA hσ hε g 0 ⟨le_rfl,hT.le⟩

end Source
end EulerLean.Patch.MaterialClosedDiskForcing
