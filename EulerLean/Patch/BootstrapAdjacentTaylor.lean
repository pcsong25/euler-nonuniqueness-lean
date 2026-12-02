import EulerLean.Patch.BootstrapAdjacentGrowth
import EulerLean.Patch.BootstrapAdjacentPole
import EulerLean.Patch.OutgoingReceiverGradientModelC1

/-! The sharp Taylor expansion of the actual four donor densities on
the entire doubled receiver macroball. Its pole follows the true exterior
trajectory, and its excess tensor uses the same measured outgoing turn. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentTaylor
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic GeneralPairs
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry SourceNormalizationJetsC1
open OutgoingReceiverGradientModelHelper
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison
open private actual_receiver_costs_at sharp_stage_at from EulerLean.Patch.OutgoingSharpStagePaymentC1
open private receiver_gradient_model_at from EulerLean.Patch.OutgoingReceiverGradientModelC1
open scoped ENNReal

def cost (C:Constants) : ℝ := 19200*C.Kout^2+2048*(4*C.Cpair)*(5*C.Kout+1)

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) → k+1≤N →
      outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L (k+1)*S≤H →
      BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      let E:=BootstrapAdjacentGrowth.error hg (k+1) tin+(eta q L (k+1))^2
      let turn:=hg.2.2.choose (k+1)*r.baseDirection
      E≤1 ∧ ∀v∈Icc (0:ℝ) S,∀X:Plane,
        X∈Metric.closedBall (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane)) (2*C.δloc*R L k) →
        ReceiverGradientModelData 1 q L C.δloc tin C.Kout A (4*C.Cpair) (1/256) (cost C) E v k
          (h.evolution 1).vorticity (canonicalTags h 1) (normalizedShift r) turn X := by
  obtain ⟨A,hA,hmodel⟩:=BootstrapAdjacentReceiverMoment.exists_bound h3 C hC hK hArc hcone
  obtain ⟨G,hG,z₀,hz,hgrowth⟩:=BootstrapAdjacentGrowth.exists_allowance h3 C hC hK hArc hcone
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hmodel,hgrowth,BootstrapDonorMaterial.eventually_all_four h3 C hC (Rcore:=1/256) (by norm_num),
    eventually_margins h3 hC.1] with L hmodel hgrowth hfour hlarge
  intro N k hq B r h H tin S hg hk hout hS hend herr
  let n:=k+1
  let u:=normalizedShift r
  let turn:=hg.2.2.choose n*r.baseDirection
  have hgrow:=hgrowth hg hk hout hS hend herr
  refine ⟨hgrow.2.1,?_⟩
  intro v hv X hx
  let t:=time tin (tau q L n) v
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hk hout
  have ht:t∈Icc tin H:=⟨le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 (tau_pos q L n).le) tin).trans hend⟩
  have hD:=BootstrapAdjacentPole.geometry hg hlarge.1 hlarge.2.1 hlarge.2.2.1 hk hout ht (a:=1/256) (by norm_num)
    ((show 8*(d q L n*(1/256/2))≤2*d q L n by linarith only [d_pos q L n]).trans (hlarge.2.2.2 n)) X hx
  have hshape:=BootstrapOutgoingPairGeometry.at_time hg hArc hcone hK hk hout hv.1 ht.2
  have hMid:=hgrow.2.2.2 v hv
  have hpair:0<C.Cpair:=hC.2.2.2.2.2.2.2.2.2.2.1
  have hu:=normalized_shift hg.2.1 hK
  have hj:=hu.2.1 v (hu.1.trans_le hv.1)
  have hcost:=actual_receiver_costs_at u turn (hmodel hg hk hout hS hend v hv) (hfour hg hk hout hS hend)
    (ap:=1/4) (by norm_num) (by norm_num) (by norm_num) hv hK (by positivity) (zero_le_one.trans hG)
    hgrow.2.2.1 hj.2 hj.1 hMid.1
    ⟨⟨(by norm_num:(1:ℝ)/4<1/2).trans_le hshape.2.1.1,hshape.2.1.2⟩,
      ⟨(by norm_num:(1:ℝ)/4<1/2).trans_le hshape.2.2.1.1,hshape.2.2.1.2⟩,hMid.2.2⟩ X hD.1
  exact receiver_gradient_model_at u turn X (sharp_stage_at u turn X hcost hD.1 hD.2.2.2.1 hD.2.2.2.2)

end EulerLean.Patch.BootstrapAdjacentTaylor
