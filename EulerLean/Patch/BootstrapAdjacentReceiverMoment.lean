import EulerLean.Patch.BootstrapDonorTensor
import EulerLean.Patch.HierarchyOutgoingPairReceiverModelC1
import Batteries.Tactic.OpenPrivate

/-! The actual adjacent donor has circulation ratio γ in receiver units.
The tensor about the same physical exterior trajectory scales by γσ².
The reference is rotated once, when the original donor enters. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentReceiverMoment
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry HierarchyOutgoingPairReceiverModelHelper
open private receiver_model_at from EulerLean.Patch.HierarchyOutgoingPairReceiverModelC1

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) → k+1≤N →
      outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L (k+1)*S≤H →
      let turn:=hg.2.2.choose (k+1)
      let ζ:=discrepancy (centered h 1 (k+1) tin) (RotationNormalization.rotateConfiguration turn (r.config r.Ta))
      ∀v∈Icc (0:ℝ) S, ReceiverUnitModelData 1 q L C.δloc k (h.evolution 1).vorticity
        (canonicalTags h 1) tin C.Kout A (ζ+(eta q L (k+1))^2) v (normalizedShift r) (turn*r.baseDirection) := by
  obtain ⟨A,hA,hB⟩:=BootstrapDonorTensor.exists_bound h3 C hC hK hArc hcone
  refine ⟨A,hA,?_⟩
  filter_upwards [hB] with L hmodel
  intro N k hq B r h H tin S hg hk hout hS hend
  dsimp only
  intro v hv
  exact receiver_model_at _ _ (hmodel hg hk hout hS hend v hv) hv.1 (zero_le_one.trans hA)

end EulerLean.Patch.BootstrapAdjacentReceiverMoment
