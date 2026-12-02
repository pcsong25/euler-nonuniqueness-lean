/-
Joint C1 radius regularity is derived from the actual positive-radius
Banach path and the SAME analytic area chart. Genuine smooth angular
evaluation, not separately assigned partial derivatives, supplies C1
regularity on the physical time-angle product. Actual Frechet partials
are then identified with genuine one-variable jets by the chain rule
and uniqueness. No joint-radius differential or boundary transport is
an input oracle.
-/
import EulerLean.Patch.WienerJointAngularEvaluation
import EulerLean.Patch.WienerAreaChartAnalytic

noncomputable section
namespace EulerLean.Patch.WienerJointRadius
open Set Filter Metric WeightedWienerSpace WienerProjections WienerChartProfileConvergence
open FourierAngularDerivative WienerAreaChartAnalytic
open scoped Topology ContDiff
local notation "E" => Space ℤ

theorem contDiffOn_reconstruction {σ : ℝ} (hσ : 0<σ) {s : Set ℝ} {r : ℝ→E}
    (hr : ContDiffOn ℝ 1 r s) :
    ContDiffOn ℝ 1 (fun p:ℝ×ℝ=>1+(angular (coefficients (CircularMultiplier.weight σ 1) (r p.1)) p.2).re)
      (s ×ˢ univ) := by
  have hR : ContDiffOn ℝ 1 (fun p:ℝ×ℝ=>r p.1) (s ×ˢ univ) :=
    hr.comp contDiff_fst.contDiffOn (fun _ hp=>hp.1)
  have hPair := hR.prodMk (contDiff_snd.contDiffOn : ContDiffOn ℝ 1 (Prod.snd:ℝ×ℝ→ℝ) (s ×ˢ univ))
  have hEval := (WienerJointAngularEvaluation.contDiff_joint hσ).comp_contDiffOn hPair
  exact contDiffOn_const.add (Complex.reCLM.contDiff.comp_contDiffOn hEval)

theorem radius_eq_reconstruction {σ : ℝ} (hσ : 0≤σ) (g : E) (θ : ℝ) :
    WienerRadialChart.radius hσ (WienerAreaChart.coordinate hσ g) θ=
      1+(angular (coefficients (CircularMultiplier.weight σ 1) (radialState hσ g)) θ).re := rfl

theorem contDiffOn_radius {σ : ℝ} (hσ : 0<σ) {s : Set ℝ} {g : ℝ→E}
    (hg : ContDiffOn ℝ 1 g s) (hsmall : ∀t∈s,‖g t‖<1/64) :
    ContDiffOn ℝ 1 (fun p:ℝ×ℝ=>WienerRadialChart.radius hσ.le
      (WienerAreaChart.coordinate hσ.le (g p.1)) p.2) (s ×ˢ univ) := by
  have hChart : ContDiffOn ℝ 1 (radialState hσ.le) (ball (0:E) (1/64)) := by
    intro a ha
    exact (((contDiffAt_radialState hσ.le a (mem_ball_zero_iff.mp ha)).restrict_scalars ℝ).of_le
      (by simp)).contDiffWithinAt
  have hr := hChart.comp hg (fun t ht=>mem_ball_zero_iff.mpr (hsmall t ht))
  have hh := contDiffOn_reconstruction hσ hr
  apply hh.congr
  intro p _
  exact radius_eq_reconstruction hσ.le (g p.1) p.2

theorem time_partial_eq {R : ℝ×ℝ→ℝ} {D : (ℝ×ℝ) →L[ℝ] ℝ} {t θ rate : ℝ}
    (hD : HasFDerivAt R D (t,θ)) (ht : HasDerivAt (fun s=>R (s,θ)) rate t) :
    D (1,0)=rate := by
  have hh := hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  exact hh.unique ht

theorem angle_partial_eq {R : ℝ×ℝ→ℝ} {D : (ℝ×ℝ) →L[ℝ] ℝ} {t θ slope : ℝ}
    (hD : HasFDerivAt R D (t,θ)) (hθ : HasDerivAt (fun a=>R (t,a)) slope θ) :
    D (0,1)=slope := by
  have hh := hD.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  exact hh.unique hθ

end EulerLean.Patch.WienerJointRadius
