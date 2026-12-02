import EulerLean.Vortex.LocalChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Compact rotation-saturated source charts and genuine contact witnesses

Source pp.12,33--35. The set is the literal inverse source box with
arbitrary common phase and the original bounded midpoint offset. Its
compactness uses the existing compact base box and the compact Circle,
with exact orientation-shift identities, never cutoff-coordinate bounds.
Every member retains the original positive-C labeled branch and one true
open physical-chart anchor. Continuous strict-past membership therefore
retains an actual chart witness at positive contact time. No phase path,
new orbit, quiet nonexit, crossing or shooting selection is constructed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceQuietChartClosure
open Set Filter FullChartSmooth
open scoped Topology

def sourceBox:Set AxesOffset:=
  {x|∃p:Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧ x=inverseTuple p}

private def turn (q:Circle) (x:AxesOffset):AxesOffset:=
  (((q:ℂ)*x.1.1,(q:ℂ)*x.1.2),x.2)

private theorem continuous_turn:Continuous (fun z:Circle×AxesOffset=>turn z.1 z.2):=by
  unfold turn
  fun_prop

private theorem turn_exp (θ:ℝ) (x:AxesOffset):turn (Circle.exp θ) x=axesRotation θ x:=by
  have hphase:(Circle.exp θ:ℂ)=Reconstruction.phase θ:=by
    simp only [Circle.coe_exp,Reconstruction.phase,mul_comm]
  rw [turn,axesRotation_apply,hphase]

private theorem image_eq:
    (fun z:Parameters×Circle=>turn z.2 (inverseTuple z.1)) '' (baseBox ×ˢ univ)=sourceBox:=by
  ext x
  constructor
  · rintro ⟨⟨p,q⟩,⟨hp,_⟩,rfl⟩
    obtain ⟨θ,rfl⟩:=Circle.exp_surjective q
    refine ⟨p+orientationShift θ,?_,?_,?_⟩
    · simpa only [orientationShift,Prod.fst_add,add_zero] using hp.1
    · have hξ:‖p.2.2‖≤1/16:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2.2
      simpa only [orientationShift,Prod.snd_add,add_zero] using hξ
    · change turn (Circle.exp θ) (inverseTuple p)=inverseTuple (p+orientationShift θ)
      rw [inverseTuple_orientation_shift,turn_exp]
  · rintro ⟨p,hp,hξ,rfl⟩
    let p0:Parameters:=(p.1,(0,p.2.2))
    have hp0:p0∈baseBox:=by
      refine ⟨hp,?_,?_⟩
      · exact ⟨by change -Real.pi/8≤0;linarith only [Real.pi_pos],
          by change (0:ℝ)≤Real.pi/8;positivity⟩
      · simpa only [Metric.mem_closedBall,dist_zero_right] using hξ
    refine ⟨(p0,Circle.exp p.2.1),⟨hp0,mem_univ _⟩,?_⟩
    change turn (Circle.exp p.2.1) (inverseTuple p0)=inverseTuple p
    rw [turn_exp]
    have hShift:p0+orientationShift p.2.1=p:=by
      simp only [p0,orientationShift,Prod.mk_add_mk,add_zero,zero_add,Prod.mk.eta]
    exact (inverseTuple_orientation_shift p0 p.2.1).symm.trans (congrArg inverseTuple hShift)

theorem isCompact_sourceBox:IsCompact sourceBox:=by
  have hInv:ContinuousOn (fun z:Parameters×Circle=>inverseTuple z.1) (baseBox ×ˢ univ):=
    contDiffOn_inverseTuple.continuousOn.comp continuousOn_fst (fun _ hz=>baseBox_subset_domain hz.1)
  have hMap:ContinuousOn (fun z:Parameters×Circle=>turn z.2 (inverseTuple z.1)) (baseBox ×ˢ univ):=
    continuous_turn.comp_continuousOn (continuous_snd.continuousOn.prodMk hInv)
  rw [←image_eq]
  exact (isCompact_baseBox.prod (isCompact_univ: IsCompact (univ:Set Circle))).image_of_continuousOn hMap

/-- An actual source witness retains both labeled right-half-plane guards
and positive C, with a true open-chart anchor rather than a cutoff inference. -/
theorem physical_anchor {x:AxesOffset} (hx:x∈sourceBox):
    ∃θ:ℝ,x∈LocalChart.physicalDomain θ:=by
  obtain ⟨p,hp,_,rfl⟩:=hx
  exact ⟨p.2.1,LocalChart.inverseTuple_mem_physicalDomain p.2.1 p
    (LocalChart.source_box_mem_parameterDomain p.2.1 p hp
      (by simpa only [sub_self,abs_zero] using (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ)≤8))))⟩

/-- Genuine closed-set contact for the SAME continuous axes path.
The positive contact hypothesis excludes the empty strict-past interval. -/
theorem at_contact {T t:ℝ} (ht:0<t) (htT:t≤T) (γ:ℝ→AxesOffset)
    (hγ:ContinuousOn γ (Icc (0:ℝ) T)) (hPast:∀s∈Ico (0:ℝ) t,γ s∈sourceBox):
    γ t∈sourceBox ∧ ∃θ:ℝ,γ t∈LocalChart.physicalDomain θ ∧
      inverseTuple (ForwardChart.forward θ (γ t))=γ t:=by
  have hPre:IsClosed {s∈Icc (0:ℝ) T|γ s∈sourceBox}:=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc isCompact_sourceBox.isClosed
  have hSub:Ico (0:ℝ) t⊆{s∈Icc (0:ℝ) T|γ s∈sourceBox}:=
    fun s hs=>⟨⟨hs.1,hs.2.le.trans htT⟩,hPast s hs⟩
  have hContact:γ t∈sourceBox:=by
    apply ((closure_minimal hSub hPre) ?_).2
    rw [closure_Ico ht.ne]
    exact ⟨ht.le,le_rfl⟩
  obtain ⟨θ,hθ⟩:=physical_anchor hContact
  exact ⟨hContact,θ,hθ,LocalChart.inverseTuple_forward θ (γ t) hθ⟩

end EulerLean.Vortex.SourceQuietChartClosure
