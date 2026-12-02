/-
Actual regularity of the SAME selected center before applying the source
material-Jacobian estimates. Genuine continuity of the actual radial mean,
derived from the density and physical compact stream, upgrades the proved
interior center jet to C1. The physical center retains the true eta^2 clock
and its derivative is exactly eta^-1 times that SAME core mean.

For the original local exterior, genuine weighted mean equality transfers
the already proved source center jet. No new center, second derivative,
moving-frame smoothness, centroid identity or forcing jet is assumed. The
existing transport/first-moment construction establishes separately that
this selected center is the actual probability centroid. No source-uniform
lifetime or deformation/proportional estimate is asserted here.
-/
import EulerLean.Patch.WienerExteriorMatching
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace EulerLean.Patch.WienerCenterTimeRegularity
open Set Filter MeasureTheory Euler WeightedWienerSpace
open scoped Topology
local notation "E" => Space ℤ

theorem contDiffOn_center {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
    {g:ℝ→E} {c:ℝ→Plane} (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
    (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η P g c s) s):
    ContDiffOn ℝ 1 c (Ioo 0 T) := by
  have hm:ContinuousOn (WienerCoreIntervalField.mean hρ.le η P g c) (Icc 0 T):=
    (WienerCoreIntervalField.properties hρ hT hη hg hsmall hReal hHigh hP hcP hc 0).1
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  refine ⟨fun s hs=>(hCD s hs).differentiableAt.differentiableWithinAt,?_⟩
  apply ((hm.mono Ioo_subset_Icc_self).const_smul η).congr
  intro s hs
  exact (hCD s hs).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn s hs)

theorem physical_center_contDiffOn {η T:ℝ} (hη:0<η) {c:ℝ→Plane}
    (hc:ContDiffOn ℝ 1 c (Ioo 0 T)):
    ContDiffOn ℝ 1 (fun τ:ℝ=>c (τ/η^2)) (Ioo 0 (η^2*T)) := by
  apply hc.comp (contDiff_id.div_const (η^2)).contDiffOn
  intro τ hτ
  exact ⟨div_pos hτ.1 (sq_pos_of_pos hη),
    (div_lt_iff₀ (sq_pos_of_pos hη)).mpr (by simpa only [id_eq,mul_comm] using hτ.2)⟩

theorem physical_center_jet {η T:ℝ} (hη:0<η) {c mean:ℝ→Plane}
    (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • mean s) s) {τ:ℝ} (hτ:τ∈Ioo (0:ℝ) (η^2*T)):
    HasDerivAt (fun t:ℝ=>c (t/η^2)) (η⁻¹ • mean (τ/η^2)) τ := by
  have hs:τ/η^2∈Ioo (0:ℝ) T:=⟨div_pos hτ.1 (sq_pos_of_pos hη),
    (div_lt_iff₀ (sq_pos_of_pos hη)).mpr (by simpa only [mul_comm] using hτ.2)⟩
  have hd:HasDerivAt (fun t:ℝ=>t/η^2) ((η^2)⁻¹) τ:=by
    simpa only [one_div,id_eq] using (hasDerivAt_id τ).div_const (η^2)
  have hh:=(hCD _ hs).scomp τ hd
  convert! hh using 1
  rw [smul_smul]
  congr 1
  field_simp

theorem contDiffOn_original_center {ρ η T:ℝ} (hρ:0<ρ) (hT:0≤T) (hη:0<η)
    {g:ℝ→E} {c:ℝ→Plane} (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
    (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {V:ℝ→Plane→Plane}
    (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest P (η^2*s,x)=V (η^2*s) x)
    (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c
      (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
        (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s):
    ContDiffOn ℝ 1 c (Ioo 0 T) ∧
      ContDiffOn ℝ 1 (fun τ:ℝ=>c (τ/η^2)) (Ioo 0 (η^2*T)) := by
  have hd:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η P g c s) s:=by
    intro s hs
    exact WienerExteriorMatching.center_jet_transfer hρ.le hη g (c:=c)
      ((hsmall s (Ioo_subset_Icc_self hs)).trans (by norm_num)) hP
      (he s (Ioo_subset_Icc_self hs)) (hCD s hs)
  have hC:=contDiffOn_center hρ hT hη hg hc hsmall hReal hHigh hP hcP hd
  exact ⟨hC,physical_center_contDiffOn hη hC⟩

end EulerLean.Patch.WienerCenterTimeRegularity
