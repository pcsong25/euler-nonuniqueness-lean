import EulerLean.Patch.BootstrapNormalizedSourceData
import EulerLean.Patch.BootstrapOutgoingPairEntry
import EulerLean.Patch.ActualMeasuredScatteringDirection
import Batteries.Tactic.OpenPrivate

/-! The measured direction in Section 5 is the limiting velocity
coordinate of the auxiliary isolated orbit through the actual outgoing
state. Its polar angle here is always taken from that state. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapScatteringDirection
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs RotationNormalization
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry
open private rotation_inverse rotation_norm rotation_sub from EulerLean.Patch.ActualMeasuredScatteringDirection
open scoped Topology
variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

def angle (h:Pair q L N hq) (n:ℕ) (t:ℝ) : ℝ :=
  Complex.arg (ExitMap.exitDirection (centered h 1 n t))

def turn (h:Pair q L N hq) (n:ℕ) (t:ℝ) : Circle := Circle.exp (angle h n t)

def referenceState (r:Reference) (e:Circle) : Configuration :=
  SourceArcCenteredReference.reference e (normalizedShift r) 0

def error (h:Pair q L N hq) (r:Reference) (n:ℕ) (t:ℝ) (e:Circle) : ℝ :=
  discrepancy (centered h 1 n t) (referenceState r e)

theorem component_bound (y z:Configuration) : ‖y-z‖≤2*discrepancy y z := by
  let E:=discrepancy y z
  have hd₁:‖d₁ y-d₁ z‖≤E:=(le_max_left _ _).trans (le_max_left _ _)
  have hd₂:‖d₂ y-d₂ z‖≤E:=(le_max_right _ _).trans (le_max_left _ _)
  have hm₁:‖m₁ y-m₁ z‖≤E:=(le_max_left _ _).trans (le_max_right _ _)
  have hm₂:‖m₂ y-m₂ z‖≤E:=(le_max_right _ _).trans (le_max_right _ _)
  have hE:0≤E:=(norm_nonneg _).trans hd₁
  have hsim {a b:Plane} (ha:‖a‖≤E) (hb:‖b‖≤E):
      ‖a+b/2‖≤2*E ∧ ‖a-b/2‖≤2*E:=by
    have h₁:=norm_add_le a (b/2)
    have h₂:=norm_sub_le a (b/2)
    rw [norm_div,Complex.norm_two] at h₁ h₂
    constructor <;> linarith only [h₁,h₂,ha,hb,hE]
  apply (pi_norm_le_iff_of_nonneg (by change 0≤2*E;positivity)).mpr
  intro i
  have h₁:=hsim hm₁ hd₁
  have h₂:=hsim hm₂ hd₂
  fin_cases i
  · exact (le_of_eq (congrArg norm (by change y 0-z 0=(m₁ y-m₁ z)+(d₁ y-d₁ z)/2;unfold m₁ d₁;ring))).trans h₁.1
  · exact (le_of_eq (congrArg norm (by change y 1-z 1=(m₂ y-m₂ z)+(d₂ y-d₂ z)/2;unfold m₂ d₂;ring))).trans h₂.1
  · exact (le_of_eq (congrArg norm (by change y 2-z 2=(m₁ y-m₁ z)-(d₁ y-d₁ z)/2;unfold m₁ d₁;ring))).trans h₁.2
  · exact (le_of_eq (congrArg norm (by change y 3-z 3=(m₂ y-m₂ z)-(d₂ y-d₂ z)/2;unfold m₂ d₂;ring))).trans h₂.2

def Auxiliary (y:Configuration) : Prop :=
  let sol:=ExitMap.selectedOrbit y
  ExitMap.IsForwardOrbit y sol ∧ NeighborScattering.velocity₁ sol≠0 ∧
    Tendsto (fun t=>m₁ (field (sol t))) atTop (𝓝 (NeighborScattering.velocity₁ sol)) ∧
    ‖ExitMap.exitDirection y‖=1

theorem auxiliary {y:Configuration} {e:Circle} (hr:r.valid C) (hK:1024≤C.Kout)
    (hh:‖y-referenceState r e‖<1/4096) : Auxiliary y := by
  let u:=normalizedShift r
  let x:=rotateConfiguration e⁻¹ y
  have hid:rotateConfiguration e x=y:=rotation_inverse e y
  have heq:‖x-ReferenceMargins.reference u‖=‖y-referenceState r e‖:=by
    rw [←hid]
    change _=‖rotateConfiguration e x-rotateConfiguration e (ReferenceMargins.reference u)‖
    rw [←rotation_sub,rotation_norm]
  have hn:=normalized_shift hr (by linarith : 16≤C.Kout)
  obtain ⟨_,_,hsource⟩:=BootstrapNormalizedSourceData.exists_bound (by linarith) hn
  have hy:=ActualMeasuredScatteringDirection.auxiliary_orbit hn.1 hK hsource (heq.trans_lt hh) e
  rwa [hid] at hy

theorem identifies (hg:Regime C B r h H) (hK:1024≤C.Kout) {tin:ℝ} (hn:n≤N)
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin)
    (hζ:error h r n tin (turn h n tin)≤1/16384) :
    let y:=centered h 1 n tin
    let e:=turn h n tin
    Auxiliary y ∧ (e:Plane)=ExitMap.exitDirection y ∧ measured h n tin (referenceState r e)=error h r n tin e := by
  let y:=centered h 1 n tin
  let e:=turn h n tin
  have hnear:‖y-referenceState r e‖<1/4096:=(component_bound y (referenceState r e)).trans_lt
    (by change 2*error h r n tin e<1/4096;linarith only [hζ])
  have ha:=auxiliary hg.2.1 hK hnear
  let d:Circle:=⟨ExitMap.exitDirection y,mem_sphere_zero_iff_norm.mpr ha.2.2.2⟩
  have hd:turn h n tin=d:=Circle.exp_arg d
  exact ⟨ha,congrArg Subtype.val hd,measured_eq hg hn hout _⟩

theorem lift_family {X:Type*} [TopologicalSpace X] (hr:r.valid C) (hK:1024≤C.Kout)
    (y:X→Configuration) (hy:Continuous y) (θ:X→ℝ) (hθ:Continuous θ)
    (hnear:∀x,‖y x-referenceState r (Circle.exp (θ x))‖<1/4096) :
    ∃Θ:X→ℝ,Continuous Θ ∧ ∀x,Auxiliary (y x) ∧
      (Circle.exp (Θ x):Plane)=ExitMap.exitDirection (y x) ∧
      |Θ x-θ x|≤72*Real.pi*‖y x-referenceState r (Circle.exp (θ x))‖ ∧
      ‖ExitMap.exitDirection (y x)-(Circle.exp (θ x):Plane)‖≤144*‖y x-referenceState r (Circle.exp (θ x))‖ := by
  have hn:=normalized_shift hr (by linarith : 16≤C.Kout)
  obtain ⟨_,_,hsource⟩:=BootstrapNormalizedSourceData.exists_bound (by linarith) hn
  obtain ⟨Θ,hcont,hΘ⟩:=ActualMeasuredScatteringDirection.lift_actual_family hn.1 hK hsource y hy θ hθ hnear
  exact ⟨Θ,hcont,fun x=>⟨auxiliary hr hK (hnear x),hΘ x⟩⟩

end EulerLean.Patch.BootstrapScatteringDirection
