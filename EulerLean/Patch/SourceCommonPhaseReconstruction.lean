import EulerLean.Patch.SourceCommonPhasePaths
import EulerLean.Vortex.LocalChart

/-!
# Exact quiet initial anchor and reconstruction from the actual common phase

Source PDF12 (2.4),46--47,69. The original quiet saddle data have common
phase zero. Their actual positive-axis principal argument equals half the
relative argument on the genuine positive branch, even for nonzero quiet
U. Thus the explicit anchor of the transported-phase producer is exactly0;
no reference pi/4 angle is substituted for the actual axis argument.

Conversely, BOTH labeled polar identities with the actual relative arg,
positive A and positive C reconstruct the full original inverseTuple,
including its literal midpoint offset and actual A/U/V formulas. Actual
kernel/chart identities recover the radii and saddle coordinates before
reconstruction. No supplied full-chart identity or principal common-angle
claim is used, and the common phase may be any real lift.

These are static geometric applications. They choose no orbit, physical
rotation or moving phase and assert no joint parameter continuity, Euler
jet, relative forcing, crossing or stage construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCommonPhaseReconstruction
open Set Vortex Reconstruction SourceCommonPhasePaths

private theorem arg_phase {φ : ℝ} (hφ : φ∈Ioc (-Real.pi) Real.pi) :
    Complex.arg (phase φ)=φ := by
  have hlo : -Real.pi<(Complex.I*(φ:ℂ)).im := by
    simpa only [Complex.I_mul_im,Complex.ofReal_re] using hφ.1
  have hhi : (Complex.I*(φ:ℂ)).im≤Real.pi := by
    simpa only [Complex.I_mul_im,Complex.ofReal_re] using hφ.2
  simpa only [phase,Complex.log_im,Complex.I_mul_im,Complex.ofReal_re] using
    congrArg Complex.im (Complex.log_exp hlo hhi)

theorem quiet_anchor {A U V : ℝ} (hA : 0<A) (hU : |U|≤1/16) (hV : |V|≤1/16) :
    let p:=fromSaddle A U V 0
    Complex.arg p.1-relativePhase p/2=0 := by
  let R:=inverseRadius A ((U+V)/2)
  let φ:=inverseAngle ((U+V)/2) ((V-U)/2)
  have hR : 0<R := inverseRadius_pos _ _ hA
  have hφ : φ∈Ioo (0:ℝ) Real.pi := inverseAngle_mem_Ioo _ _ (small_chart_inverse_domain U V hU hV)
  have hφArg : φ∈Ioc (-Real.pi) Real.pi :=
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans hφ.1,hφ.2.le⟩
  have hHalf : φ/2∈Ioc (-Real.pi) Real.pi :=
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans (half_pos hφ.1),
      (half_le_self hφ.1.le).trans hφ.2.le⟩
  have hRel : relativePhase (positive A R φ 0,negative A R φ 0)=φ := by
    unfold relativePhase
    rw [cross_product,Complex.arg_real_mul _
      (mul_pos (positiveRadius_pos _ _ hA) (negativeRadius_pos _ _ hR)),arg_phase hφArg]
  have hArg : Complex.arg (positive A R φ 0)=φ/2 := by
    rw [positive,zero_add,Complex.arg_real_mul _ (positiveRadius_pos _ _ hA),arg_phase hHalf]
  change Complex.arg (positive A R φ 0)-relativePhase (positive A R φ 0,negative A R φ 0)/2=0
  rw [hArg,hRel,sub_self]

theorem inverseTuple_of_polars {q : FullChartSmooth.AxesOffset} (θ : ℝ)
    (hA : 0<Intrinsic.A q.1.1 q.1.2) (hC : 0<Intrinsic.C q.1.1 q.1.2)
    (hz : q.1.1=(‖q.1.1‖:ℂ)*phase (θ+relativePhase q.1/2))
    (hw : q.1.2=(‖q.1.2‖:ℂ)*phase (θ-relativePhase q.1/2)) :
    FullChartSmooth.inverseTuple ((Intrinsic.A q.1.1 q.1.2,
      ActualSaddle.U q.1.1 q.1.2,ActualSaddle.V q.1.1 q.1.2),(θ,q.2))=q := by
  have hp : 0<(q.1.1*star q.1.2).im :=
    pos_of_mul_pos_right hC (by norm_num : (0:ℝ)≤2)
  have hnz : q.1.1≠0 := by
    intro h
    have hh:=hp
    rw [h,zero_mul,Complex.zero_im] at hh
    exact hh.false
  have hnw : q.1.2≠0 := by
    intro h
    have hh:=hp
    rw [h,star_zero,mul_zero,Complex.zero_im] at hh
    exact hh.false
  have hR := Intrinsic.R_pos hnz hnw
  have hφ : relativePhase q.1∈Ioo (0:ℝ) Real.pi := by
    have hArgNe : Complex.arg (q.1.1*star q.1.2)≠0 :=
      fun h=>hp.ne' (Complex.arg_eq_zero_iff.mp h).2
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) hArgNe.symm,
      Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')⟩
  have hB : Intrinsic.B q.1.1 q.1.2=Intrinsic.R q.1.1 q.1.2*Real.cos (relativePhase q.1) := by
    dsimp only [Intrinsic.B,Intrinsic.R,relativePhase]
    calc
      _=2*(‖q.1.1*star q.1.2‖*Real.cos (Complex.arg (q.1.1*star q.1.2))) :=
        congrArg (fun r:ℝ=>2*r) (Complex.norm_mul_cos_arg _).symm
      _=_ := by rw [norm_mul,norm_star];ring
  change (fromSaddle (Intrinsic.A q.1.1 q.1.2) (ActualSaddle.U q.1.1 q.1.2)
    (ActualSaddle.V q.1.1 q.1.2) θ,q.2)=q
  rw [ActualSaddle.U_eq_shapeU _ _ _ hA hR hB,ActualSaddle.V_eq_shapeV _ _ _ hA hR hB,
    LocalChart.fromSaddle_shape_inverse _ _ _ _ hA hR hφ]
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · simpa only [positive,LocalChart.positiveRadius_actual] using hz.symm
  · simpa only [negative,LocalChart.negativeRadius_actual] using hw.symm

end EulerLean.Patch.SourceCommonPhaseReconstruction
