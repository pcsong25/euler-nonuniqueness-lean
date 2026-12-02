import EulerLean.Patch.BootstrapOutgoingEntryLocalization
import EulerLean.Patch.BootstrapNativePairHistory
import EulerLean.Patch.SourceOutgoingEntryMatchingC1

/-! Initial outgoing errors on the same native canonical finite history.
The exterior trajectory is truly anchored at the current original mean. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePairMatching
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales GeneralPairs
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open BootstrapOutgoingPairReference SourceNormalizationJetsC1 RotationNormalization
open scoped ENNReal Topology

/-- The two actual initial errors, retaining the original total flow and
its physical-zero tag age. This predicate is numerical, not an input
concentration or outgoing-stage certificate. -/
def Errors {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference)
    (n:ℕ) (tout T:ℝ) (Q:Circle) (E:ℝ) : Prop :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tout τ d μ
  let y:Configuration:=fun i=>TransportMoment.centroid (ν i) 0
  let c:=CanonicalClusterExteriorReferenceC1.reference T (h.evolution 1).vorticity (Gamma q L n) μ tout
  let z:=SourceArcCenteredReference.reference (Q*r.baseDirection) (normalizedShift r) 0
  (‖d₁ y-d₁ z‖+‖d₂ y-d₂ z‖≤E) ∧
    ‖m₁ y-d⁻¹ • c tout-m₁ z‖+‖m₂ y-d⁻¹ • c tout-m₂ z‖≤E

theorem from_configuration {q L H T tout ε:ℝ} {N n:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (hT:0<T) (hTH:T≤H) (ht:tout∈Icc (0:ℝ) T)
    (Q:Circle) (hε:0≤ε)
    (hclose:‖centered h 1 n tout-rotateConfiguration Q (r.config r.Ta)‖≤ε) :
    Errors h r n tout T Q (4*ε) := by
  have hf:=BootstrapNativePairHistory.transport hg hT.le hTH
  have hd:=d_pos q L n
  have hτ:=tau_pos q L n
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tout (tau q L n) (d q L n) μ
  let y:Configuration:=fun i=>TransportMoment.centroid (ν i) 0
  have hRaw:=SourceOutgoingEntryMatchingC1.entry_at_time hT hd hτ (le_refl (0:ℝ)) ht.1
    (show tout+tau q L n*0≤T by simpa using ht.2) (show (0:ℝ)∈Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (Gamma q L n) μ (initial h 1 n) (fun i=>(hf.2.2 n i).1)
    (fun i=>(disk_properties h 1 n i).1 1) (fun i=>(disk_properties h 1 n i).1 ⊤)
    (fun i=>(disk_properties h 1 n i).2.2.2) (fun i=>(hf.2.2 n i).2)
  have ht1:tout∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (hTH.trans hg.2.2.choose_spec.2.1.1.2)⟩
  have hc:=BootstrapArcMaterial.normalized_centered h hg.1 1 n tout 0 (by simpa using ht1)
  simp only [mul_zero,add_zero] at hc
  have hz:SourceArcCenteredReference.reference (Q*r.baseDirection) (normalizedShift r) 0=
      rotateConfiguration Q (r.config r.Ta):=by
    rw [reference_eq]
    simp only [add_zero]
  have hh:‖(fun i=>y i-SourceRigidResidual.mean y)-
      SourceArcCenteredReference.reference (Q*r.baseDirection) (normalizedShift r) 0‖≤ε:=by
    rw [hz]
    change ‖(fun i=>ClusterCorrectedTransport.centers ν i 0-
      SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j 0))-
      rotateConfiguration Q (r.config r.Ta)‖≤ε
    rw [hc]
    exact hclose
  have he:=(hRaw.2.2.2.2 _ ε hh)
  dsimp only [Errors]
  simp only [time,mul_zero,add_zero] at he
  exact ⟨he.2.1,he.2.2.trans (by linarith only [hε])⟩

/-- One scale before every cutoff and measured query pays BOTH actual
initial error sums for every positive tested original horizon. -/
theorem eventually_errors {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) {E:ℝ} (hE:0<E) :
    ∀ᶠ L:ℝ in atTop,∀{H tout T:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H → n≤N →
      BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      0<T → T≤H → tout≤T →
      ∀turn:ℕ→Circle,Matched C r h H turn → Errors h r n tout T (turn n) E := by
  filter_upwards [BootstrapOutgoingEntryLocalization.eventually_all_entries h3 hv B hU hδ ha hk
    (div_pos hE (by norm_num:(0:ℝ)<4))] with L hAll
  intro H tout T N n hq h hg hn hout hT hTH hTout turn hm
  have htout:0≤tout:=(BootstrapPairImpulseGeometry.entry_offset hg hn hout).1.1
  have he:=from_configuration hg hT hTH ⟨htout,hTout⟩ (turn n)
    (div_nonneg hE.le (by norm_num:(0:ℝ)≤4)) (hAll hg hn hout turn hm).le
  simpa only [show 4*(E/4)=E by ring] using he

end EulerLean.Patch.BootstrapNativePairMatching
