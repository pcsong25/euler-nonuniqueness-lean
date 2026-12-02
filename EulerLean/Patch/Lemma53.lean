import EulerLean.Patch.BootstrapOutgoingPairComparison
import EulerLean.Patch.BootstrapOutgoingPairEntry

/-! Lemma 5.3, printed pp. 41–42. The isolated comparison is the native
reference shifted by its fixed outgoing section time and rotated by the
single turn already matched to this finite Euler history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry Definition41 BootstrapSectionTimes SourceNormalizationJetsC1
open BootstrapOutgoingPairReference BootstrapOutgoingPairComparison BootstrapOutgoingPairEntry

namespace Lemma53
variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

def errors (h:Pair q L N hq) (n:ℕ) (tin:ℝ) (z:ℝ→Configuration) (s:ℝ) : ℝ×ℝ :=
  let dₙ:=d q L n
  let τ:=tau q L n
  let μ:=canonicalTags h 1 n
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
  let y:=fun i=>TransportMoment.centroid (ν i) s
  (max ‖GeneralPairs.d₁ y-GeneralPairs.d₁ (z s)‖ ‖GeneralPairs.d₂ y-GeneralPairs.d₂ (z s)‖,
    max ‖GeneralPairs.m₁ y-dₙ⁻¹ • c (time tin τ s)-GeneralPairs.m₁ (z s)‖
        ‖GeneralPairs.m₂ y-dₙ⁻¹ • c (time tin τ s)-GeneralPairs.m₂ (z s)‖)

def Estimate (h:Pair q L N hq) (n:ℕ) (tin S K C_D C_G ζ:ℝ) (z:ℝ→Configuration) : Prop :=
  Bounds h n tin S K C_D C_G z ∧
    ∀s∈Icc (0:ℝ) S,
      let E:=(eta q L n)^2
      let M:=HierarchyRemoteClockCapsC1.clockCap q L n
      (errors h n tin z s).1≤C_G*(ζ+E+M*s) ∧
      (errors h n tin z s).2≤C_G*((ζ+E)*(1+s)+M*(s+s^2))

theorem estimate {tin S K C_D C_G:ℝ} {z:ℝ→Configuration} (hb:Bounds h n tin S K C_D C_G z) :
    Estimate h n tin S K C_D C_G (measured h n tin (z 0)) z := by
  refine ⟨hb,fun s hs=>?_⟩
  have hz:max (errors h n tin z 0).1 (errors h n tin z 0).2=measured h n tin (z 0):=by
    simp only [errors,measured,time,mul_zero,add_zero]
  rw [←hz]
  exact hb.2.2.2 s hs

end Lemma53

/-- The same choice of constants works on all sufficiently large fixed
scales, before the cutoff, the original histories and every closed time.
The first clause applies at each actual outgoing section. The second
specializes to the genuine finest stage, with initial discrepancy zero. -/
theorem lemma_5_3 {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive)
    (hK:16≤C.Kout) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ C_D≥(1:ℝ),∃ C_G≥(1:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants} {r:Reference}
        {h:Pair q L N hq} {H:ℝ}, Regime C B r h H →
      ∃ turn:ℕ→Circle,Matched C r h H turn ∧ Geometry C h H r.orbit (fun n=>turn n*r.baseDirection) ∧
      let z:=fun n s=>RotationNormalization.rotateConfiguration (turn n) (r.config (r.Ta+s))
      (∀n≤N,∀tin,outgoing q L N n H C.hStar C.Rout (tags h)=some tin →
        ∀S≥0,tin+tau q L n*S≤H →
          Lemma53.Estimate h n tin S C.Kout C_D C_G (discrepancy (centered h 1 n tin) (z n 0)) (z n)) ∧
      outgoing q L N N H C.hStar C.Rout (tags h)=some 0 ∧ measured h N 0 (z N 0)=0 ∧
        ∀S≥0,tau q L N*S≤H → Lemma53.Estimate h N 0 S C.Kout C_D C_G 0 (z N) := by
  obtain ⟨C_D,hD,C_G,hG,hAll⟩:=exists_comparison h3 C hC hK hArc hcone
  refine ⟨C_D,hD,C_G,hG,?_⟩
  filter_upwards [hAll] with L hL
  intro N hq B r h H hg
  let turn:=hg.2.2.choose
  have hm:Matched C r h H turn:=hg.2.2.choose_spec.1
  have hu:=normalized_shift hg.2.1 hK
  let z:=fun n s=>RotationNormalization.rotateConfiguration (turn n) (r.config (r.Ta+s))
  have hWindow (n:ℕ) (hn:n≤N) {tin:ℝ} (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin)
      (S:ℝ) (hS:0≤S) (hend:tin+tau q L n*S≤H) :
      Lemma53.Estimate h n tin S C.Kout C_D C_G (measured h n tin (z n 0)) (z n):=by
    have hBounds:=hL hg hn hout hS hend hu (turn n*r.baseDirection)
    rw [reference_eq r (turn n)] at hBounds
    exact Lemma53.estimate hBounds
  have hout:outgoing q L N N H C.hStar C.Rout (tags h)=some 0:=(top_pair N (tags h) (le_rfl:(0:ℝ)≤0)).2.1
  have hZero:measured h N 0 (z N 0)=0:=by simpa only [z,add_zero] using top_zero hg hm
  refine ⟨turn,hm,hg.2.2.choose_spec.2.1,fun n hn tin hi S hs hend=>?_,hout,hZero,fun S hs hend=>?_⟩
  · rw [←measured_eq hg hn hi]
    exact hWindow n hn hi S hs hend
  · simpa only [hZero] using hWindow N le_rfl hout S hs (by simpa only [zero_add] using hend)

end EulerLean.Patch
