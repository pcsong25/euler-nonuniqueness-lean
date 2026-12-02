import EulerLean.Patch.BootstrapDonorImpulse
import EulerLean.Patch.HierarchyAllIndexImpulseRemainderC1
import EulerLean.Patch.HierarchySignedImpulseRemainderC1

/-! Full-age differential inequality for the genuine signed dipole.
The Hessian at a positive index is evaluated using the preceding,
coarser radius. Index zero uses the all-index Hessian estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorImpulse
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal
variable {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

def hessian (q L:ℝ) (n:ℕ) : ℝ :=
  256*Scales.h L^beta q*R L (n-1)^(nu q-3)

theorem rate (hg:Regime C B r h H) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L)
    (mode:Fin 2) (hn:n≤N) (ht:t∈Ioo (0:ℝ) H) :
    let μ:=canonicalTags h mode
    let I:=impulse q L μ n
    let F:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
    let c:=SourceRigidResidual.mean (fun i=>center (μ n i t))
    let M:=64*Scales.h L^beta q
    let A:=hessian q L n*Gamma q L n*groupedCost μ n t
    HasDerivAt I (deriv I t) t ∧ ‖fderiv ℝ F c‖≤M ∧
      ‖deriv I t-fderiv ℝ F c (I t)‖≤A ∧ ‖deriv I t‖≤M*‖I t‖+A := by
  let μ:=canonicalTags h mode
  let I:=impulse q L μ n
  let F:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
  let c:=SourceRigidResidual.mean (fun i=>center (μ n i t))
  have htH:=Ioo_subset_Icc_self ht
  have ht₁:t∈Ioo (0:ℝ) 1:=⟨ht.1,ht.2.trans_le hg.2.2.choose_spec.2.1.1.2⟩
  have hloc:=hg.2.1.1.1
  have hloc1:=hg.2.1.1.2.1.le
  obtain ⟨hf,hw,htag⟩:=on_unit h hg.1 mode
  have hi (k:ℕ) (i:Fin 4):=disk_properties h mode k i
  have now (k:ℕ) (i:Fin 4):=BootstrapArcMaterial.probability_at hg mode htH k i
  have car (k:ℕ) (hk:k≤N) (i:Fin 4):=BootstrapChartMaterial.macro_carrier hg mode htH hk i
  have hc:=NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i=>center (μ n i t))
    (BootstrapArcMaterial.macro_centroid hg mode htH hn)
  have hm:c∈Metric.closedBall (reference h mode t+(R L n:Plane)) (2*C.δloc*R L n):=
    Metric.closedBall_subset_closedBall (show C.δloc*R L n≤2*C.δloc*R L n by
      nlinarith only [mul_pos hloc (R_pos L n)]) hc
  have heps (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hG:=(HierarchyExteriorFiniteGradient.gradient_bound hg.1 hL hScale hloc.le hloc1 hn strength heps
    (fun k i=>μ k i t) (reference h mode t) c (fun k _ i=>memLp_one_iff_integrable.mp ((now k i).1 1))
    (fun k _ i=>(now k i).2.1) (fun k _ i=>(now k i).2.2.1) car hm).2.2
  have hRem:‖deriv I t-fderiv ℝ F c (I t)‖≤hessian q L n*Gamma q L n*groupedCost μ n t:=by
    cases n with
    | zero =>
      exact (HierarchyAllIndexImpulseRemainderC1.at_time zero_lt_one hg.1 hL hloc hloc1 hn hf hw
        (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) μ
        (initial h mode) (fun k _ i=>(htag k i).1) (EventuallyEq.of_eq (initial_partition h mode))
        (fun k _ i=>(hi k i).1 1) (fun k _ i=>(hi k i).1 ⊤) (fun k _ i=>Eventually.of_forall (hi k i).2.1)
        (fun k _ i=>(hi k i).2.2.1) (fun i=>(hi 0 i).2.2.2) (fun i=>(htag 0 i).2.1)
        t ht₁ (reference h mode t) car).2.2
    | succ k =>
      exact (HierarchySignedImpulseRemainderC1.at_time zero_lt_one hg.1 hL hloc hloc1 hn hf hw
        (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) μ
        (initial h mode) (fun j _ i=>(htag j i).1) (EventuallyEq.of_eq (initial_partition h mode))
        (fun j _ i=>(hi j i).1 1) (fun j _ i=>(hi j i).1 ⊤) (fun j _ i=>Eventually.of_forall (hi j i).2.1)
        (fun j _ i=>(hi j i).2.2.1) (fun i=>(hi (k+1) i).2.2.2) (fun i=>(htag (k+1) i).2.1)
        t ht₁ (reference h mode t) car).2.2
  have hOp:=(ContinuousLinearMap.le_opNorm (fderiv ℝ F c) (I t)).trans
    (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  exact ⟨((dynamics h hg.1 mode hn).2.1 t ht₁).differentiableAt.hasDerivAt,hG,hRem,
    (norm_le_norm_sub_add (deriv I t) (fderiv ℝ F c (I t))).trans
      ((add_le_add hRem hOp).trans_eq (add_comm _ _))⟩

end EulerLean.Patch.BootstrapDonorImpulse
