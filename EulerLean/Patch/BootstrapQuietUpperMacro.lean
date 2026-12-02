import EulerLean.Patch.BootstrapDonorTails
import Batteries.Tactic.OpenPrivate

/-! The quiet part of (5.4) throughout the doubled receiver macroball.
This allows arbitrary fixed multiples of the native receiver diameter
in the neighboring-point estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuietUpperMacro
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1
open private pay from EulerLean.Patch.PhysicalNeutralGradientTails
open scoped ENNReal
variable {q L H t:ℝ} {N k:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

theorem bound_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H)
    (X:Plane) (hx:X∈Metric.closedBall (reference h 0 t+(R L k:Plane)) (2*C.δloc*R L k)) :
    let τ:=tau q L k
    let ρ:=timeRatio q L k
    let age:=t/τ
    let U:=HierarchyNormalizedRemoteSplit.upper q L N k strength (canonicalTags h 0) t
    let A:=impulseConstant*(positionRatio q L k)^2*(ρ*age+age^2)
    let P:=costConstant*ρ
    HasFDerivAt U (fderiv ℝ U X) X ∧ HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) X) X ∧
      τ*‖fderiv ℝ U X‖/epsilon q L k≤32*A+192*P ∧
      (τ*R L k)*‖fderiv ℝ (fderiv ℝ U) X‖/epsilon q L k≤192*A+1536*P := by
  let μ:=canonicalTags h 0
  let U:=HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let J:=Finset.Ico (k+1) (N+1)
  let SI:=∑j∈J,‖impulse q L μ j t‖
  let SB:=∑j∈J,Gamma q L j*groupedCost μ j t
  let τ:=tau q L k
  let Rn:=R L k
  have hR:0<Rn:=R_pos L k
  have hτ:0<τ:=tau_pos q L k
  obtain ⟨hf,_,htag⟩:=on_unit h hg.1 0
  have hi (j:ℕ) (i:Fin 4):=disk_properties h 0 j i
  have hraw:=HierarchyUpperNeutralSpatialC1.bounds (q:=q) (n:=k) hL hg.2.1.1.1.le hg.2.1.1.2.1.le le_rfl
    hf μ (initial h 0) (fun j _ i=>(htag j i).1) (fun j _ i=>(hi j i).1 1) (fun j _ i=>(hi j i).1 ⊤)
    (fun j _ i=>Eventually.of_forall (hi j i).2.1) (fun j _ i=>(hi j i).2.2.1) t
    ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩ (reference h 0 t) X (fun _ hj i=>BootstrapChartMaterial.macro_carrier hg 0 ht hj i) hx
  obtain ⟨_,_,_,_,_,_,_,_,_,hD,hH,hD',hH'⟩:=hraw
  have hsum (a b:ℝ) (p m:ℕ): (∑j∈J,(a*‖impulse q L μ j t‖/(Rn/2)^p+
      b*Gamma q L j*groupedCost μ j t/(Rn/2)^m))=a*SI/(Rn/2)^p+b*SB/(Rn/2)^m:=by
    simp only [SI,SB,Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,mul_assoc]
  change ‖fderiv ℝ U X‖≤∑j∈J,(2*‖impulse q L μ j t‖/(Rn/2)^3+6*Gamma q L j*groupedCost μ j t/(Rn/2)^4) at hD'
  change ‖fderiv ℝ (fderiv ℝ U) X‖≤∑j∈J,(6*‖impulse q L μ j t‖/(Rn/2)^4+24*Gamma q L j*groupedCost μ j t/(Rn/2)^5) at hH'
  rw [hsum] at hD' hH'
  have hI0:0 ≤ impulseConstant:=by dsimp only [impulseConstant];positivity
  have hC0:0≤costConstant:=by norm_num [costConstant]
  have hImp (j:ℕ) (hj:j∈J):=BootstrapDonorImpulse.on_chart_prefix_of_zero hg hzero hU hδ hArc hcone
    hL hScale 0 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht (fun _ _=>Or.inl rfl)
  have hCost (j:ℕ) (hj:j∈J):groupedCost μ j t≤costConstant*((d q L j)^2+Gamma q L j*0):=by
    simpa only [costConstant,mul_zero,add_zero] using BootstrapDonorCost.chart hg hU hδ hArc hcone 0
      (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht (Or.inl rfl)
  obtain ⟨hI,hB⟩:=DeepNeutralTail.weights hg.1 hL hI0 hC0 ht.1 (le_refl (0:ℝ)) k k N
    (fun j=>‖impulse q L μ j t‖) (fun j=>groupedCost μ j t)
    (fun j hj=>(hImp j hj).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (mul_nonneg hI0 (Real.rpow_nonneg (h_pos L).le _))
        (Real.rpow_nonneg (R_pos L (j-1)).le _)))) hCost
  simp only [div_self (Gamma_pos q L (k+1)).ne',one_pow,div_self (Real.rpow_pos_of_pos (R_pos L k) _).ne',
    mul_one,zero_div,add_zero] at hI hB
  refine ⟨hD.differentiableAt.hasFDerivAt,hH.differentiableAt.hasFDerivAt,?_⟩
  apply pay (epsilon_pos (L_pos_of_log_eight_le hL) q k) (hI.trans_eq (by dsimp only [timeRatio];ring))
    (hB.trans_eq (by dsimp only [timeRatio];ring))
  · exact (mul_le_mul_of_nonneg_left hD' hτ.le).trans_eq (by dsimp only [SI,SB,J,τ,Rn];field_simp [hR.ne'];ring)
  · exact (mul_le_mul_of_nonneg_left hH' (mul_pos hτ hR).le).trans_eq (by dsimp only [SI,SB,J,τ,Rn];field_simp [hR.ne'];ring)

theorem bound (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H)
    (X:Plane) (hx:X∈Metric.closedBall (reference h 0 t+(R L k:Plane)) (2*C.δloc*R L k)) :
    let τ:=tau q L k
    let ρ:=timeRatio q L k
    let age:=t/τ
    let U:=HierarchyNormalizedRemoteSplit.upper q L N k strength (canonicalTags h 0) t
    let A:=impulseConstant*(positionRatio q L k)^2*(ρ*age+age^2)
    let P:=costConstant*ρ
    HasFDerivAt U (fderiv ℝ U X) X ∧ HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) X) X ∧
      τ*‖fderiv ℝ U X‖/epsilon q L k≤32*A+192*P ∧
      (τ*R L k)*‖fderiv ℝ (fderiv ℝ U) X‖/epsilon q L k≤192*A+1536*P := by
  exact bound_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) hU hδ hArc hcone hL hScale ht X hx

end EulerLean.Patch.BootstrapQuietUpperMacro
