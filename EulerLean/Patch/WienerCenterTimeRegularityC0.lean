import EulerLean.Patch.WienerCoreIntervalFieldC0
import EulerLean.Patch.WienerCenterTimeRegularity

/-!
# True center C1 on the original C0 exterior clock

Source PDF pp.86--87. Genuine actual core-mean continuity upgrades the
already constructed interior center equation to C1. The same compact
scalar stream has only spatially smooth slices and actual closed spatial
gradient/Hessian C0; no temporal infinity is inferred. The physical
center retains its eta-squared clock and its actual eta-inverse mean jet.
No centroid identification, new center, second derivative or forcing jet
is assumed. Original-tag identification supplies the centroid separately.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerCenterTimeRegularityC0
open Set Euler WeightedWienerSpace
open scoped Topology

theorem contDiffOn_center {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
    {g:ℝ→Space ℤ} {c:ℝ→Plane}
    (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
    (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
    {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,Pe (τ,x)=0)
    (hPe:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
    (hG:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc (0:ℝ) (η^2*T) ×ˢ univ))
    (hH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc (0:ℝ) (η^2*T) ×ˢ univ))
    (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s) :
    ContDiffOn ℝ 1 c (Ioo 0 T) ∧
      ContDiffOn ℝ 1 (fun τ:ℝ=>c (τ/η^2)) (Ioo 0 (η^2*T)) ∧
      ∀τ∈Ioo (0:ℝ) (η^2*T),HasDerivAt (fun t:ℝ=>c (t/η^2))
        (η⁻¹ • WienerCoreIntervalField.mean hρ.le η Pe g c (τ/η^2)) τ := by
  have hm := (WienerCoreIntervalFieldC0.properties hρ hT hη hg hsmall hReal hHigh
    hK hs hPe hG hH hc 0).1
  have hC : ContDiffOn ℝ 1 c (Ioo 0 T) := by
    apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    refine ⟨fun s hs=>(hCD s hs).differentiableAt.differentiableWithinAt,?_⟩
    apply ((hm.mono Ioo_subset_Icc_self).const_smul η).congr
    intro s hs
    exact (hCD s hs).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn s hs)
  exact ⟨hC,WienerCenterTimeRegularity.physical_center_contDiffOn hη hC,
    fun τ hτ=>WienerCenterTimeRegularity.physical_center_jet hη hCD hτ⟩

end EulerLean.Patch.WienerCenterTimeRegularityC0
