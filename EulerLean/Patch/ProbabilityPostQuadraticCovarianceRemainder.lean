import EulerLean.Foundation.KernelTaylorRemainder
import EulerLean.Foundation.PostQuadraticCovarianceCubic
import EulerLean.Foundation.PostQuadraticInverseFourDifference
import EulerLean.Patch.PairVariance

/-! Source44: center the EXISTING cubic gradient coefficient at an actual
patch centroid, then integrate using genuine probability moments. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.KernelGradient.PostQuadraticCenteredScalarRemainder

private theorem centered_remainder_identity {a c δ:Plane}
    (ha:a≠0) (hac:a-c≠0) (hacδ:a-c-δ≠0):
    scalarTaylorRemainder a (c+δ)-scalarTaylorRemainder a c-
        scalarTaylorRemainderDerivative a c*δ=
      -Complex.I*((1/(a-c-δ)^2-1/(a-c)^2-2*δ/(a-c)^3-3*δ^2/(a-c)^4)+
        3*δ^2*(1/(a-c)^4-1/a^4)):=by
  simp only [scalarTaylorRemainder,scalarTaylorRemainderDerivative,sub_add_eq_sub_sub]
  field_simp [ha,hac,hacδ]
  ring

private theorem norm_centered_remainder_le {a c δ:Plane} {D r:ℝ}
    (hD:0<D) (ha:‖a‖=D) (hc:‖c‖≤D/2) (hfar:8*r≤D) (hδ:‖δ‖≤r):
    ‖scalarTaylorRemainder a (c+δ)-scalarTaylorRemainder a c-
      scalarTaylorRemainderDerivative a c*δ‖≤
      1024*(‖c‖+r)*‖δ‖^2/D^5:=by
  obtain ⟨ha0,hac,hLower⟩:=KernelReciprocalTaylor.half_distance_lower hD ha hc
  have hA:0<‖a-c‖:=(half_pos hD).trans_le hLower
  have hr:0≤r:=(norm_nonneg δ).trans hδ
  have hδA:‖δ‖≤‖a-c‖/2:=by linarith
  have hPole:=KernelReciprocalTaylor.half_distance_lower hA rfl hδA
  have hCubic:=PostQuadraticCovarianceCubic.norm_inv_sq_cubic_remainder_le hA rfl hδA
  have hInv:=EulerLean.PostQuadraticInverseFourDifference.inverse_four_difference hD ha hc
  have hLocal:
      ‖1/(a-c-δ)^2-1/(a-c)^2-2*δ/(a-c)^3-3*δ^2/(a-c)^4‖≤
        768*r*‖δ‖^2/D^5:=by
    calc
      _≤24*‖δ‖^3/‖a-c‖^5:=hCubic
      _≤24*‖δ‖^3/(D/2)^5:=div_le_div_of_nonneg_left (by positivity)
        (pow_pos (half_pos hD) _) (pow_le_pow_left₀ (half_pos hD).le hLower 5)
      _=768*‖δ‖^3/D^5:=by field_simp;ring
      _≤768*r*‖δ‖^2/D^5:=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hD.le _)
        nlinarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖δ‖)]
  have hShift:‖3*δ^2*(1/(a-c)^4-1/a^4)‖≤720*‖c‖*‖δ‖^2/D^5:=by
    simp only [norm_mul,norm_pow]
    norm_num only [Complex.norm_ofNat]
    calc
      _≤3*‖δ‖^2*(240*‖c‖/D^5):=mul_le_mul_of_nonneg_left hInv (by positivity)
      _=_:=by ring
  rw [centered_remainder_identity ha0 hac hPole.2.1]
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
  calc
    _≤‖1/(a-c-δ)^2-1/(a-c)^2-2*δ/(a-c)^3-3*δ^2/(a-c)^4‖+
        ‖3*δ^2*(1/(a-c)^4-1/a^4)‖:=norm_add_le _ _
    _≤768*r*‖δ‖^2/D^5+720*‖c‖*‖δ‖^2/D^5:=add_le_add hLocal hShift
    _=(768*r+720*‖c‖)*‖δ‖^2/D^5:=by ring
    _≤1024*(‖c‖+r)*‖δ‖^2/D^5:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hr,norm_nonneg c]) (sq_nonneg ‖δ‖))
      (pow_nonneg hD.le _)

open Set Filter MeasureTheory Patch Patch.CorrectedEnergyStatic
open scoped ENNReal

theorem probability_average {μ : Plane → ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y) = 1)
    {r : ℝ} (hr : 0 < r)
    (hcarrier : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (center μ) r → μ y = 0)
    (x b : Plane) (hD : 0 < ‖x-b‖) (hc : ‖center μ-b‖ ≤ ‖x-b‖/2) (hfar : 8*r ≤ ‖x-b‖) :
    let c := center μ
    let F := fun y : Plane => taylorRemainderCoefficient (x-b) (y-b)
    let L := antiLinear (scalarTaylorRemainderDerivative (star (x-b)) (star (c-b)))
    Integrable μ volume ∧ Integrable (fun y : Plane => μ y • y) volume ∧
    Integrable (fun y : Plane => μ y • (y-c)) volume ∧
    Integrable (fun y : Plane => μ y*‖y-c‖^2) volume ∧
    Integrable (fun y : Plane => μ y • F y) volume ∧
    Integrable (fun y : Plane => μ y • F c) volume ∧
    Integrable (fun y : Plane => μ y • L (y-c)) volume ∧
    Integrable (fun y : Plane => μ y • (F y-F c-L (y-c))) volume ∧
    HasFDerivAt F L c ∧ (∫ y : Plane, μ y • L (y-c)) = 0 ∧
    (∫ y : Plane, μ y • (F y-F c-L (y-c))) = (∫ y : Plane, μ y • F y)-F c ∧
    ‖(∫ y : Plane, μ y • F y)-F c‖ ≤
      1024*(‖c-b‖+r)*variance μ/‖x-b‖^5 := by
  let c := center μ
  let F := fun y : Plane => taylorRemainderCoefficient (x-b) (y-b)
  let L := antiLinear (scalarTaylorRemainderDerivative (star (x-b)) (star (c-b)))
  have hMom := PairVariance.integrable_centered_moments hTop hcarrier c
  have hFirst : Integrable (fun y : Plane => μ y • y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier continuousOn_id
  have hCenterPole := KernelReciprocalTaylor.half_distance_lower hD rfl hc
  have hA : 0 < ‖(x-b)-(c-b)‖ := (half_pos hD).trans_le hCenterPole.2.2
  have hNoPole (y : Plane) (hy : y ∈ Metric.closedBall c r) : (x-b)-(y-b) ≠ 0 := by
    have hyN : ‖y-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hHalf : ‖y-c‖ ≤ ‖(x-b)-(c-b)‖/2 := by linarith [hCenterPole.2.2]
    have hh := KernelReciprocalTaylor.half_distance_lower hA rfl hHalf
    rw [show (x-b)-(y-b) = ((x-b)-(c-b))-(y-c) by simp only [sub_sub_sub_cancel_right]]
    exact hh.2.1
  have hFD (y : Plane) (hy : y ∈ Metric.closedBall c r) :
      HasFDerivAt F (antiLinear
        (scalarTaylorRemainderDerivative (star (x-b)) (star (y-b)))) y := by
    have hh := hasFDerivAt_taylorRemainderCoefficient hCenterPole.1 (hNoPole y hy)
    simpa only [F,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      hh.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const b)
  have hRow : Integrable (fun y : Plane => μ y • F y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier
      (fun y hy => (hFD y hy).continuousAt.continuousWithinAt)
  have hConst : Integrable (fun y : Plane => μ y • F c) volume := hMom.1.smul_const _
  have hLin : Integrable (fun y : Plane => μ y • L (y-c)) volume := by
    simpa only [map_smul] using L.integrable_comp hMom.2.1
  have hRem : Integrable (fun y : Plane => μ y • (F y-F c-L (y-c))) volume := by
    apply ((hRow.sub hConst).sub hLin).congr
    filter_upwards [] with y
    simp only [Pi.sub_apply,smul_sub]
  have hLinZero : (∫ y : Plane, μ y • L (y-c)) = 0 := by
    calc
      _ = L (∫ y : Plane, μ y • (y-c)) := by
        simpa only [map_smul] using L.integral_comp_comm hMom.2.1
      _ = 0 := by
        rw [show (∫ y : Plane, μ y • (y-c)) = 0 from
          CenteredDensityEstimate.first_moment_centroid hTop hcarrier hmass,map_zero]
  have hEq : (∫ y : Plane, μ y • (F y-F c-L (y-c))) =
      (∫ y : Plane, μ y • F y)-F c := by
    have hS1 := integral_sub hRow hConst
    have hS2 := integral_sub (hRow.sub hConst) hLin
    simp only [Pi.sub_apply] at hS1 hS2
    simp_rw [smul_sub]
    rw [hS2,hS1,integral_smul_const,hmass,one_smul,hLinZero,sub_zero]
  have hPoint (y : Plane) (hy : y ∈ Metric.closedBall c r) :
      ‖F y-F c-L (y-c)‖ ≤ (1024*(‖c-b‖+r)/‖x-b‖^5)*‖y-c‖^2 := by
    have hyN : ‖y-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hh := norm_centered_remainder_le (a := star (x-b)) (c := star (c-b))
      (δ := star (y-c)) hD (norm_star (x-b))
      (by simpa only [norm_star] using hc) hfar
      (by simpa only [norm_star] using hyN : ‖star (y-c)‖ ≤ r)
    have he : F y-F c-L (y-c) =
        scalarTaylorRemainder (star (x-b)) (star (c-b)+star (y-c))-
          scalarTaylorRemainder (star (x-b)) (star (c-b))-
          scalarTaylorRemainderDerivative (star (x-b)) (star (c-b))*star (y-c) := by
      dsimp only [F,L,taylorRemainderCoefficient]
      rw [antiLinear_apply,←star_add,show (c-b)+(y-c) = y-b by rw [add_comm,sub_add_sub_cancel]]
    rw [he]
    simpa only [norm_star,div_mul_eq_mul_div] using hh
  refine ⟨hMom.1,hFirst,hMom.2.1,hMom.2.2,hRow,hConst,hLin,hRem,
    hFD c (Metric.mem_closedBall_self hr.le),hLinZero,hEq,?_⟩
  change ‖(∫ y : Plane, μ y • F y)-F c‖ ≤
    1024*(‖c-b‖+r)*(∫ y : Plane, μ y*‖y-c‖^2)/‖x-b‖^5
  rw [←hEq,show 1024*(‖c-b‖+r)*(∫ y : Plane, μ y*‖y-c‖^2)/‖x-b‖^5 =
    (1024*(‖c-b‖+r)/‖x-b‖^5)*(∫ y : Plane, μ y*‖y-c‖^2) by ring,
    ←integral_const_mul]
  apply norm_integral_le_of_norm_le (hMom.2.2.const_mul (1024*(‖c-b‖+r)/‖x-b‖^5))
  filter_upwards [hpos,hcarrier] with y hy hs
  by_cases hin : y ∈ Metric.closedBall c r
  · rw [norm_smul,Real.norm_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left (hPoint y hin) hy).trans_eq (by ring)
  · simp only [hs hin,zero_smul,norm_zero,zero_mul,mul_zero,le_refl]

end EulerLean.KernelGradient.PostQuadraticCenteredScalarRemainder
