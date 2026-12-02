import EulerLean.Patch.NeutralPairMeanDefectCrossQuotientIntegralC0
import EulerLean.Patch.NeutralPairRotationBudgetC0

/-!
# Noncircular neutral mean-frame budget with the source cross quotient

Source PDF25,80--81. Closed per-ball spatial C2/Hessian bounds and the
literal cross-center A inequality give the actual mean-relative cost.
No gradient estimate on a connecting convex region is needed. SAME
original transport derives mean jets and genuine W integrability before
integrating. The common translation cancels; its shared averaging ERROR
is retained and paid by a late eta guard after Cv is fixed. The prior
allowance A0+ellPlus+2 is independent of Cv. No concentration or support
improvement is supplied as a conclusion; stopped variance remains an
honest provisional input discharged by the earlier C1 pair theorem.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairCrossQuotientRotationBudgetC0
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics
open NeutralPairRotationBudgetC0 (allowance)
open scoped ENNReal Topology

theorem rotation_budget {T r ell:ℝ} (hT:0<T) (hr:0<r) (hell:0<ell) (hrEll:r≤ell/8)
    {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ} {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1) (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (huC:ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T×ˢuniv))
    {U:ℝ} (hU:0≤U) (hSpeed:∀t∈Icc (0:ℝ) T,∀x,‖u t x‖≤U)
    (hsep:∀t∈Icc (0:ℝ) T,ell≤‖separation μ t‖)
    (hcore:∀t∈Icc (0:ℝ) T,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (A H:ℝ→ℝ)
    (hA0:∀t∈Icc (0:ℝ) T,0≤A t)
    (hC2:∀t∈Icc (0:ℝ) T,∀i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField strengths μ u t) x)
    (hH:∀t∈Icc (0:ℝ) T,∀i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField strengths μ u t)) x‖≤H t)
    (hCross:∀t∈Icc (0:ℝ) T,
      ‖ClusterVarianceDynamics.exteriorField strengths μ u t (centroid (μ 0) t)-
        ClusterVarianceDynamics.exteriorField strengths μ u t (centroid (μ 1) t)‖≤A t*‖separation μ t‖)
    {ellPlus Cv η:ℝ} (hCv:0≤Cv)
    (hUpper:∀t∈Icc (0:ℝ) T,‖separation μ t‖≤2*ellPlus)
    (hVar:∀t∈Icc (0:ℝ) T,
      CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)≤Cv*η^2)
    {δ A₀:ℝ} (hPlus:0≤ellPlus) (hδ:δ≤1)
    (B:ℝ→ℝ)
    (hAm:AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBm:AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hHm:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hB0:∀t∈Icc (0:ℝ) T,0≤B t)
    (hSup:∀t∈Icc (0:ℝ) T,A t≤A₀)
    (hBudgetI:Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBudget:(∫t in 0..T,NeutralPairVarianceConcentration.budget A B H t)≤δ)
    (hη:0<η) (hTime:T≤η^(-1/2:ℝ))
    (hLate:Cv*((128/ell^3)*η^(3/2:ℝ)+η^2/2)≤1):
    let V:=ClusterVarianceDynamics.exteriorField strengths μ u
    let c:=SourceMeanCenter.center μ
    let W:=fun t=>(PrescribedExteriorTransport.sourceDefect strengths μ V c (deriv c) (fun _=>0) t:ℝ)
    let Crot:=allowance A₀ ellPlus
    0≤Crot ∧
    Integrable W ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∫t in 0..T,W t)≤ellPlus+1 ∧
    Integrable (RotationCost.budget A B H W (fun _=>0))
      ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∀t∈Icc (0:ℝ) T,A t+|(0:ℝ)|≤Crot) ∧
    A₀+(∫t in 0..T,RotationCost.budget A B H W (fun _=>0) t)≤Crot ∧
    sSup (A '' Icc (0:ℝ) T)+(∫t in 0..T,RotationCost.budget A B H W (fun _=>0) t)≤Crot ∧
    Integrable A ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable B ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable (fun t=>(H t)^2) ((volume:Measure ℝ).restrict (Icc 0 T)) := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField strengths μ u
  let c:=SourceMeanCenter.center μ
  let W:=fun t=>(PrescribedExteriorTransport.sourceDefect strengths μ V c (deriv c) (fun _=>0) t:ℝ)
  have hH0 (t:ℝ) (ht:t∈Icc (0:ℝ) T):0≤H t:=
    (ContinuousLinearMap.opNorm_nonneg _).trans
      (hH t ht 0 _ (Metric.mem_ball_self (mul_pos (by norm_num) hr)))
  have hAH:=NeutralPairSeparation.cost_from_budget hT.le hAm hHm hA0 hB0 hH0 hBudgetI hBudget
  have ha0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤A t:=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht=>hA0 t ht
  have hh0:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤H t:=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht=>hH0 t ht
  have hAi:Integrable A ((volume:Measure ℝ).restrict (Icc 0 T)):=
    hAH.1.mono_nonneg hAm ha0 (hh0.mono fun t ht=>le_add_of_nonneg_right ht)
  have hHi:Integrable H ((volume:Measure ℝ).restrict (Icc 0 T)):=
    hAH.1.mono_nonneg hHm hh0 (ha0.mono fun t ht=>le_add_of_nonneg_left ht)
  have hAInt:(∫t in 0..T,A t)≤δ:=by
    have hh:=intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAH.1)
      (hh0.mono fun t ht=>le_add_of_nonneg_right ht)
    exact hh.trans (hAH.2 T ⟨hT.le,le_rfl⟩).2
  have hHInt:(∫t in 0..T,H t)≤1:=by
    have hh:=intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAH.1)
      (ha0.mono fun t ht=>le_add_of_nonneg_left ht)
    exact (hh.trans (hAH.2 T ⟨hT.le,le_rfl⟩).2).trans hδ
  have hActual:=NeutralPairMeanDefectCrossQuotientIntegralC0.integrated_bound hT hr hell hrEll hflow htr
    h1 hTop hpos hmass hc hμ hu huC hU hSpeed hsep hcore A H hA0 hC2 hH hCross
    hCv hUpper hVar hAi hHi
  have hWI:Integrable W ((volume:Measure ℝ).restrict (Icc 0 T)):=hActual.1
  have hWBound:(∫t in 0..T,W t)≤ellPlus+1:=by
    have hAOne:=mul_le_mul_of_nonneg_left (hAInt.trans hδ) hPlus
    have hHOne:=mul_le_mul_of_nonneg_left hHInt (sq_nonneg η)
    have hCvOne:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHOne
      (by norm_num:(0:ℝ)≤2)) hCv
    have hh:=hActual.2.2 hη hTime
    nlinarith only [hh,hAOne,hCvOne,hLate]
  have hEq (t:ℝ):RotationCost.budget A B H W (fun _=>0) t=
      NeutralPairVarianceConcentration.budget A B H t+W t:=by
    simp [RotationCost.budget,NeutralPairVarianceConcentration.budget,deriv_const,add_assoc]
  have hRotI:Integrable (RotationCost.budget A B H W (fun _=>0))
      ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (hBudgetI.add hWI).congr (Eventually.of_forall fun t=>(hEq t).symm)
  have hSum:A₀+(∫t in 0..T,RotationCost.budget A B H W (fun _=>0) t)≤allowance A₀ ellPlus:=by
    simp_rw [hEq]
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBudgetI)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hWI)]
    dsimp only [allowance]
    linarith only [hBudget,hδ,hWBound]
  have hSupAll (t:ℝ) (ht:t∈Icc (0:ℝ) T):A t+|(0:ℝ)|≤allowance A₀ ellPlus:=by
    simp only [abs_zero,add_zero]
    exact (hSup t ht).trans (by dsimp only [allowance];linarith only [hPlus])
  have hNonempty:(A '' Icc (0:ℝ) T).Nonempty:=
    ⟨A 0,mem_image_of_mem A ⟨le_rfl,hT.le⟩⟩
  have hTotal:sSup (A '' Icc (0:ℝ) T)+(∫t in 0..T,RotationCost.budget A B H W (fun _=>0) t)
      ≤allowance A₀ ellPlus:=
    (add_le_add (csSup_le hNonempty (by rintro a ⟨t,ht,rfl⟩;exact hSup t ht)) le_rfl).trans hSum
  have hComp:=RotationCost.budget_components_integrable hAm hBm hHm hWI.aestronglyMeasurable
    ha0 ((ae_restrict_mem measurableSet_Icc).mono fun t ht=>hB0 t ht) hh0
    (Eventually.of_forall fun t=>NNReal.coe_nonneg _) hRotI
  have hCrot:0≤allowance A₀ ellPlus:=by
    have hh:0≤A₀:=(hA0 0 ⟨le_rfl,hT.le⟩).trans (hSup 0 ⟨le_rfl,hT.le⟩)
    dsimp only [allowance]
    linarith only [hh,hPlus]
  exact ⟨hCrot,hWI,hWBound,hRotI,hSupAll,hSum,hTotal,hAi,hComp.2.1,hHi,hComp.2.2.2.1⟩

end EulerLean.Patch.NeutralPairCrossQuotientRotationBudgetC0
