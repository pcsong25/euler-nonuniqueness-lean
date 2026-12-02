import EulerLean.Vortex.SourceChartCentroidVelocityDifference
import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Scales.Hierarchy

/-!
# The internal point-mean comparison on original physical clocks

Source printed50, internal terms in(5.16). The actual signed physical
point field is identified by the existing exact normalization theorem
BEFORE the full-chart mean comparison. The observing clock tau_n and
radius R_k remain independent of the source clock tau_j and size d_j.
No centroid ODE, zero mean/impulse, current chart or phase is assigned.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePhysicalPointMeanDifference
open Vortex FullChartSmooth SourceQuadraticOffsetDifference SourceNormalizationJetsC1

/-- One constant before every scale and every original physical point configuration. -/
theorem exists_bound : ∃C:ℝ,0<C ∧ ∀(q L:ℝ)(j k n:ℕ)
    (b:Fin 2→ConfigurationField.Configuration)(p:Fin 2→Parameters),
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>(Scales.d q L j)⁻¹ • b h i)=inverseTuple (p h))→
    let V:=fun h i=>∑l∈Finset.univ.erase i,
      (Scales.Gamma q L j*ConfigurationField.strength l) • kernel (b h i-b h l)
    (Scales.tau q L n/Scales.R L k)*‖SourceRigidResidual.mean (V 1)-SourceRigidResidual.mean (V 0)‖≤
      C*((Scales.tau q L n/Scales.tau q L j)*(Scales.d q L j/Scales.R L k))*
        (‖(p 1).2.2-(p 0).2.2‖+‖(p 0).2.2‖*‖shapeCoordinates (p 1)-shapeCoordinates (p 0)‖):=by
  obtain ⟨C,hC,hBound⟩:=SourceChartCentroidVelocityDifference.exists_at_state_bound
  refine ⟨C,hC,?_⟩
  intro q L j k n b p hp hξ hChart
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let Γ:=Scales.Gamma q L j
  let y:=fun h i=>d⁻¹ • b h i
  let V:=fun h i=>∑l∈Finset.univ.erase i,
    (Γ*ConfigurationField.strength l) • kernel (b h i-b h l)
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hΓ:0<Γ:=Scales.Gamma_pos q L j
  have hPoint (h:Fin 2) (i:Fin 4):ConfigurationField.field (y h) i=(τ/d) • V h i:=by
    have hh:=SourceNormalizationJetsC1.sourcePointVelocity hd hΓ (rfl:τ=d^2/Γ)
      0 ConfigurationField.strength (fun i _=>b h i) (fun _ _=>(0:Plane)) 0 i
    simpa only [PrescribedExteriorTransport.sourcePointVelocity,centers,velocity,time,
      zero_add,mul_zero,zero_smul,smul_zero,add_zero,y,V,ConfigurationField.field_eq_sum_erase] using hh
  have hCancel:(d/τ)*(τ/d)=1:=by field_simp
  have hMean (h:Fin 2):SourceRigidResidual.mean (V h)=(d/τ) •
      SourceRigidResidual.mean (ConfigurationField.field (y h)):=by
    have he:ConfigurationField.field (y h)=(τ/d) • V h:=funext (hPoint h)
    rw [he]
    simp only [SourceRigidResidual.mean,Vortex.centroid,Pi.smul_apply,←smul_add,smul_div_assoc,
      smul_smul,hCancel,one_smul]
  have hCore:=hBound (p 1) (p 0) (hp 1) (hp 0) (hξ 1) (hξ 0) (y 1) (y 0) (hChart 1) (hChart 0)
  have hScale:=mul_le_mul_of_nonneg_left hCore (div_pos hd hτ).le
  have hNorm:‖SourceRigidResidual.mean (V 1)-SourceRigidResidual.mean (V 0)‖=
      (d/τ)*‖SourceRigidResidual.mean (ConfigurationField.field (y 1))-
        SourceRigidResidual.mean (ConfigurationField.field (y 0))‖:=by
    rw [hMean,hMean,←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hd hτ).le]
  have hFinal:=mul_le_mul_of_nonneg_left hScale
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
  rw [←hNorm] at hFinal
  apply hFinal.trans_eq
  dsimp only [d,τ]
  ring

end EulerLean.Patch.SourcePhysicalPointMeanDifference
