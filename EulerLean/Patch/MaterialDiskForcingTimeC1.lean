import EulerLean.Patch.WienerCenterTimeRegularityC0
import EulerLean.Patch.OriginalWienerTagIdentification
import EulerLean.Patch.DiskExteriorForcingTimeC1
import EulerLean.Patch.MaterialDiskForcingC0

/-!
# Actual original-centroid forcing jets at first time regularity

Source PDF pp.85--87. Identification with the SAME constructed physical
graph gives true original weighted first integrability BEFORE its centroid
identity. Actual compact core-mean continuity upgrades the constructed
center equation to C1, which transfers to the ORIGINAL centroid on its
eta-squared physical clock. No original centroid jet is assumed.

Actual original exterior/spatial-Jacobian C1 then derive literal material
forcing mode jets and positive weighted derivative summability BEFORE the
sharp4*Cd*eta^4 material bound. No joint temporal infinity, second center
derivative, assigned forcing jet/sum or continuation certificate is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialDiskForcingTimeC1
open Set Filter MeasureTheory Euler WeightedWienerSpace
open scoped Topology

section ActualGraph
variable {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
variable {g:ℝ→Space ℤ} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
variable (hsPe:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,Pe (τ,x)=0)
variable (hPe:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
variable (hGPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hHPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s)
variable (hID:∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c τ)
include hρ hT hη hg hc hsmall hReal hHigh hK hsPe hPe hGPe hHPe hCD hID

theorem original_centroid :
    (∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2)) ∧
    ContDiffOn ℝ 1 (MaterialDiskForcingTime.firstMoment μ) (Ioo 0 (η^2*T)) ∧
    ∀τ∈Ioo (0:ℝ) (η^2*T),HasDerivAt (MaterialDiskForcingTime.firstMoment μ)
      (η⁻¹ • WienerCoreIntervalField.mean hρ.le η Pe g c (τ/η^2)) τ := by
  have hMoment (τ:ℝ) (hτ:τ∈Icc (0:ℝ) (η^2*T)) :
      Integrable (fun x:Plane=>μ τ x • x) volume ∧ MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2) := by
    have ht:=WienerPhysicalDensityFlow.clock_mem hη hτ
    exact OriginalWienerTagIdentification.first_moment_of_identification hρ.le hη g c
      ((hsmall _ ht).trans (by norm_num)) (hHigh _ ht) (hReal _ ht) (hID τ hτ)
  have hC:=WienerCenterTimeRegularityC0.contDiffOn_center hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD
  refine ⟨hMoment,hC.2.1.congr (fun τ hτ=>(hMoment τ (Ioo_subset_Icc_self hτ)).2),?_⟩
  intro τ hτ
  apply (hC.2.2 τ hτ).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
  exact (hMoment t (Ioo_subset_Icc_self ht)).2

theorem source_derivative_bound {U:Set (ℝ×Plane)} (hU:IsOpen U)
    {V:ℝ→Plane→Plane} (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A σ:ℝ} (hR:0<R) (hηR:η≤R/4) (hσ:σ≤1/4)
    (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
    (B:ℝ→ℝ)
    (hB:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) τ) (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤B τ) :
    ∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m:ℤ=>CircularMultiplier.weight σ 1 m*
        ‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      CircularMultiplier.wienerNorm σ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤
        (4*DiskForcingCoefficients.boundConstant)*η^4*B (η^2*s) := by
  have hb:=(original_centroid hρ hT hη hg hc hsmall hReal hHigh hK hsPe hPe hGPe hHPe hCD hID).2.1
  intro s hs
  have ht:η^2*s∈Ioo (0:ℝ) (η^2*T) :=
    ⟨mul_pos (sq_pos_of_pos hη) hs.1,mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hη)⟩
  exact DiskExteriorForcingTimeC1.source_derivative_bound isOpen_Ioo hb hU hV hG hDiv hCurl
    hR hη hηR hσ hTube ht hA (hB _ ht)

/-- Actual coefficient AC follows from the true jets, not from a supplied energy law. -/
theorem forcing_coefficient_ac (hTpos:0<T) {U:Set (ℝ×Plane)} (hU:IsOpen U)
    {V:ℝ→Plane→Plane}
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) (η^2*T) ×ˢ univ))
    (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A σ M:ℝ} (hR:0<R) (hηR:η≤R/4) (hσ:σ≤1/4) (hM:0≤M)
    (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
    (hB:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) τ) (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M) :
    ∀m:ℤ,LipschitzOnWith
      ⟨((4*DiskForcingCoefficients.boundConstant)*η^4*M)/CircularMultiplier.weight σ 1 m,
        div_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) DiskForcingCoefficients.boundConstant_pos.le)
          (pow_nonneg hη.le 4)) hM) (CircularMultiplier.weight_pos σ 1 m).le⟩
      (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc (0:ℝ) T) ∧
      AbsolutelyContinuousOnInterval (fun s=>MaterialDiskForcingTime.forcing η V μ s m) 0 T := by
  have hMoment:=(original_centroid hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID).1
  let W:ℝ→Plane→Plane:=fun s x=>V (η^2*s) x
  have hWC:ContinuousOn (Function.uncurry W) (Icc (0:ℝ) T ×ˢ univ) :=
    hVC.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp=>⟨⟨mul_nonneg (sq_nonneg η) hp.1.1,
        mul_le_mul_of_nonneg_left hp.1.2 (sq_nonneg η)⟩,hp.2⟩)
  have hForceC (m:ℤ):ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc (0:ℝ) T) := by
    apply (MaterialDiskForcingC0.continuous_disk_coefficients hη hWC hc m).congr
    intro s hs
    exact congrFun (MaterialDiskForcingTime.forcing_eq_selected hη hMoment V hs) m
  have hJets:=source_derivative_bound hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hV hG hDiv hCurl hR hηR hσ hTube hA (fun _=>M) hB
  have hCap:0≤(4*DiskForcingCoefficients.boundConstant)*η^4*M :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) DiskForcingCoefficients.boundConstant_pos.le)
      (pow_nonneg hη.le 4)) hM
  exact MaterialForcingAC.forcing_coefficient_ac hTpos hCap hForceC hJets

end ActualGraph
end EulerLean.Patch.MaterialDiskForcingTimeC1
