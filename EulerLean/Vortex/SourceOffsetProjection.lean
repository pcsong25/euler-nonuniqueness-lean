import EulerLean.Vortex.OffsetErrors
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual same-sign midpoint-offset functional and its static exterior comparison.
The inherited configuration Pi norm and the actual axes projection are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOffsetProjection
open Set ConfigurationField

def Loff : Configuration →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ (Plane×Plane) Plane).comp CenteredChart.axesCLM

theorem Loff_apply (y:Configuration):
    Loff y=(y 0+y 1-y 2-y 3)/2:=rfl

def projected (Y:Configuration) (F:Plane→Plane):Plane:=Loff (fun i=>F (Y i))

theorem Loff_constant (c:Plane):Loff (fun _:Fin 4=>c)=0:=by
  rw [Loff_apply]
  ring

theorem projected_add (Y:Configuration) (F G:Plane→Plane):
    projected Y (F+G)=projected Y F+projected Y G:=by
  exact Loff.map_add _ _

theorem projected_sub (Y:Configuration) (F G:Plane→Plane):
    projected Y (F-G)=projected Y F-projected Y G:=by
  exact Loff.map_sub _ _

theorem projected_smul (Y:Configuration) (a:ℝ) (F:Plane→Plane):
    projected Y (a • F)=a • projected Y F:=by
  exact Loff.map_smul a _

theorem projected_constant (Y:Configuration) (c:Plane):projected Y (fun _=>c)=0:=
  Loff_constant c

theorem projected_center (Y:Configuration) (F:Plane→Plane):
    projected Y (fun x=>F x-F 0)=projected Y F:=by
  change projected Y (F-(fun _=>F 0))=_
  rw [projected_sub,projected_constant,sub_zero]

theorem Loff_internal_field (Y:Configuration):Loff (field Y)=0:=
  OffsetErrors.midpointOffset_field Y

theorem hasDerivAt_offset {Y:ℝ→Configuration} {v:Configuration} {s:ℝ}
    (hY:HasDerivAt Y v s):HasDerivAt (fun t=>Loff (Y t)) (Loff v) s:=
  Loff.hasFDerivAt.comp_hasDerivAt s hY

theorem norm_Loff_le_two:‖Loff‖≤2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro Y
  rw [Loff_apply,norm_div]
  norm_num only [Complex.norm_ofNat]
  have h0:=norm_le_pi_norm Y (0:Fin 4)
  have h1:=norm_le_pi_norm Y (1:Fin 4)
  have h2:=norm_le_pi_norm Y (2:Fin 4)
  have h3:=norm_le_pi_norm Y (3:Fin 4)
  have hsum:=((norm_sub_le (Y 0+Y 1-Y 2) (Y 3)).trans
    (add_le_add (norm_sub_le (Y 0+Y 1) (Y 2)) le_rfl)).trans
      (add_le_add (add_le_add (norm_add_le (Y 0) (Y 1)) le_rfl) le_rfl)
  nlinarith only [hsum,h0,h1,h2,h3]

theorem comparison {Y0 Y1:Configuration} {F0 F1:Plane→Plane} {M D:ℝ}
    (hY0:∀i,Y0 i∈Metric.closedBall (0:Plane) 2)
    (hY1:∀i,Y1 i∈Metric.closedBall (0:Plane) 2)
    (hF0:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F0 x)
    (hF1:∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ F1 x)
    (hM:0≤M) (hD:0≤D)
    (hFM:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ F1 x‖≤M)
    (hFD:∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (F1-F0) x‖≤D):
    ‖projected Y1 F1-projected Y0 F0‖≤‖Loff‖*(M*‖Y1-Y0‖+2*D):=by
  let A:Configuration:=fun i=>F1 (Y1 i)-F1 (Y0 i)
  let B:Configuration:=fun i=>(F1-F0) (Y0 i)-(F1-F0) 0
  have hA:‖A‖≤M*‖Y1-Y0‖:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      hF1 hFM (hY0 i) (hY1 i)
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y1-Y0) i) hM)
  have hB:‖B‖≤2*D:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hD)).mpr
    intro i
    have hz:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hF1 x hx).sub (hF0 x hx)) hFD hz (hY0 i)
    exact hh.trans (by
      simpa only [sub_zero,mul_comm,dist_zero_right] using
        mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hY0 i)) hD)
  have he:projected Y1 F1-projected Y0 F0=Loff A+Loff B:=by
    rw [←projected_center Y1 F1,←projected_center Y0 F0]
    simp only [projected,←map_sub,←map_add]
    congr 1
    funext i
    dsimp only [A,B,Pi.add_apply,Pi.sub_apply]
    abel
  rw [he]
  calc
    _≤‖Loff A‖+‖Loff B‖:=norm_add_le _ _
    _≤‖Loff‖*‖A‖+‖Loff‖*‖B‖:=add_le_add (Loff.le_opNorm A) (Loff.le_opNorm B)
    _≤‖Loff‖*(M*‖Y1-Y0‖)+‖Loff‖*(2*D):=
      add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    _=‖Loff‖*(M*‖Y1-Y0‖+2*D):=by ring

end EulerLean.Vortex.SourceOffsetProjection
