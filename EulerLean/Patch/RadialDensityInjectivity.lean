/-
Static radial profile identification from genuine AE density equality.
Positive continuous circle profiles have continuous planar gauges. A
strict radius discrepancy creates a NONEMPTY OPEN region between the two
graphs. Its actual positive planar volume contradicts the AE equality of
the literal normalized pi^-1 indicator densities. Thus every angle is
identified, including the argument branch and the boundary directions.
No pointwise density equality, support/transport identity or dynamic
equation is assumed. This is the geometric overlap-matching prerequisite
in source PDF86--87; no private library source is adapted.
-/
import EulerLean.Patch.RadialGauge
import EulerLean.Patch.RadialAreaCentroid
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace EulerLean.Patch.RadialDensityInjectivity
open Set Filter MeasureTheory Euler
open scoped Topology

theorem integrable_density {R:Real.Angle→ℝ} (hR:Continuous R):
    Integrable (RadialAreaCentroid.density (fun θ:ℝ=>R θ)) volume :=
  RadialAreaCentroid.integrable_density (hR.comp (by fun_prop))

theorem profile_le_of_density_ae {R S:Real.Angle→ℝ} (hR:Continuous R) (hS:Continuous S)
    {m:ℝ} (hm:0<m) (hRm:∀θ,m≤R θ) (hSm:∀θ,m≤S θ)
    (hEq:RadialAreaCentroid.density (fun θ:ℝ=>R θ)=ᵐ[volume]
      RadialAreaCentroid.density (fun θ:ℝ=>S θ)):
    ∀θ,R θ≤S θ := by
  let RP:Unit→Real.Angle→ℝ:=fun _ θ=>R θ
  let SP:Unit→Real.Angle→ℝ:=fun _ θ=>S θ
  let rG:Plane→ℝ:=RadialGauge.gauge RP ()
  let sG:Plane→ℝ:=RadialGauge.gauge SP ()
  have hrC:Continuous rG:=
    (RadialGauge.continuous (A:=Unit) (R:=RP) (hR.comp continuous_snd) hm (fun _ θ=>hRm θ)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x:Plane=>((),x)))
  have hsC:Continuous sG:=
    (RadialGauge.continuous (A:=Unit) (R:=SP) (hS.comp continuous_snd) hm (fun _ θ=>hSm θ)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x:Plane=>((),x)))
  intro θ
  by_contra hle
  have hlt:S θ<R θ:=lt_of_not_ge hle
  let a:ℝ:=θ.toReal
  have ha:(a:Real.Angle)=θ:=Real.Angle.coe_toReal θ
  let r:ℝ:=(R θ+S θ)/2
  have hr:0<r:=by have h1:=hm.trans_le (hRm θ);have h2:=hm.trans_le (hSm θ);dsimp only [r];linarith
  have hrR:r<R θ:=by dsimp only [r];linarith only [hlt]
  have hSr:S θ<r:=by dsimp only [r];linarith only [hlt]
  let x:Plane:=r • kernelCircle 1 a
  have hxNorm:‖x‖=r:=by
    simp only [x,norm_smul,Real.norm_of_nonneg hr.le,norm_kernelCircle_eq_abs,abs_one,mul_one]
  have hxArg:(Complex.arg x:Real.Angle)=θ:=by
    have hh: (Complex.arg x:Real.Angle)=a:=by
      simpa only [RadialDomain.contour] using RadialGauge.arg_contour
        (R:=fun _:Unit=>fun _:Real.Angle=>r) (fun _ _=>hr) () a
    exact hh.trans ha
  let U:Set Plane:={y | rG y<1 ∧ 1<sG y}
  have hU:IsOpen U:=(isOpen_lt hrC continuous_const).inter (isOpen_lt continuous_const hsC)
  have hx:x∈U:=by
    change ‖x‖/R (Complex.arg x)<1 ∧ 1<‖x‖/S (Complex.arg x)
    rw [hxNorm,hxArg]
    exact ⟨(div_lt_one (hm.trans_le (hRm θ))).mpr hrR,(one_lt_div (hm.trans_le (hSm θ))).mpr hSr⟩
  have hNull:volume U=0:=measure_eq_zero_iff_ae_notMem.mpr (hEq.mono (fun y hy hyU=>by
    have hDR:y∈RadialDomain.domain (fun θ:ℝ=>R θ):=
      (RadialGauge.lt_one_iff_mem_domain (R:=RP) (fun _ θ=>hm.trans_le (hRm θ)) () y).mp hyU.1
    have hDS:y∉RadialDomain.domain (fun θ:ℝ=>S θ):=by
      intro hyS
      have hh: sG y<1:=(RadialGauge.lt_one_iff_mem_domain (R:=SP)
        (fun _ θ=>hm.trans_le (hSm θ)) () y).mpr hyS
      exact (lt_asymm hyU.2 hh)
    have he:Real.pi⁻¹=0:=by
      simpa only [RadialAreaCentroid.density,indicator_of_mem hDR,indicator_of_notMem hDS] using hy
    exact (inv_ne_zero Real.pi_ne_zero) he))
  exact (hU.measure_ne_zero volume ⟨x,hx⟩) hNull

theorem profile_eq_of_density_ae {R S:Real.Angle→ℝ} (hR:Continuous R) (hS:Continuous S)
    {m:ℝ} (hm:0<m) (hRm:∀θ,m≤R θ) (hSm:∀θ,m≤S θ)
    (hEq:RadialAreaCentroid.density (fun θ:ℝ=>R θ)=ᵐ[volume]
      RadialAreaCentroid.density (fun θ:ℝ=>S θ)):
    R=S := by
  funext θ
  exact le_antisymm (profile_le_of_density_ae hR hS hm hRm hSm hEq θ)
    (profile_le_of_density_ae hS hR hm hSm hRm hEq.symm θ)

end EulerLean.Patch.RadialDensityInjectivity
