import EulerLean.Patch.BootstrapRunningWeightedNorm
import EulerLean.Patch.BootstrapRegimeComparison

/-! Variable-endpoint measurements in the literal active comparison. All six
running suprema use the same physical clock, tagged disks, graph and real lifts. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonRunningErrors
open Set MeasureTheory Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open HierarchyQuietSelectedLowerCoordinateC1 SourceNormalizationJetsC1 ReceiverMaterialSupremum
open CurrentWeightedDifferenceIntegral

variable {q L : ℝ} {N : ℕ} {hq : 1<q} {n : ℕ}

abbrev diff (h:Pair q L N hq) (te:ℝ) (Φ:Phases n):=ReceiverFineWeightedIntegral.actualDifference q L te n (tags h) Φ
abbrev maximal (B:Constants) (h:Pair q L N hq) (te:ℝ) (Φ:Phases n) (G:Graphs n):=fun v=>
  coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) v)
abbrev err (B:Constants) (h:Pair q L N hq) (te:ℝ) (Φ:Phases n) (G:Graphs n) (s:ℝ):=
  errors (epsilon q L n) (components q L B.κ B.Λ te s n (tags h) Φ G (rate h te n Φ))
abbrev impulse (h:Pair q L N hq) (te:ℝ) (Φ:Phases n) (s:ℝ):= (positionRatio q L n)⁻¹ • (diff h te Φ s).2.2

def Analytic (B:Constants) (h:Pair q L N hq) (te S:ℝ) (Φ:Phases n) (G:Graphs n):Prop:=
  IntegrableOn (rate h te n Φ) (Icc 0 S) ∧ ContinuousOn (diff h te Φ) (Icc 0 S) ∧
    ContinuousOn (maximal B h te Φ G) (Icc 0 S)

variable {B:Constants} {h:Pair q L N hq} {te S:ℝ} {Φ:Phases n} {G:Graphs n}

theorem continuous_errors (hS:0≤S) (raw:Analytic B h te S Φ G):
    ContinuousOn (err B h te Φ G) (Icc 0 S):=by
  obtain ⟨ha,hd,hc⟩:=raw
  have hX:ContinuousOn (impulse h te Φ) (Icc 0 S):=(continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul hd.snd.snd
  have bound {E:Type} [SeminormedAddCommGroup E] {f:ℝ→E} (hf:ContinuousOn f (Icc 0 S)):=
    BootstrapRunningWeightedNorm.continuous hS ha hf
  exact (continuousOn_const.mul (bound hd.fst.snd.fst)).prodMk ((bound hd.snd.fst).prodMk
    (((((bound hd.fst.snd.snd).add (bound hd.fst.fst)).add (bound hX)).add (bound hc))))

theorem analytic_mono (raw:Analytic B h te S Φ G) {v:ℝ} (hv:v≤S):Analytic B h te v Φ G:=by
  have sub:=Icc_subset_Icc (le_refl (0:ℝ)) hv
  exact ⟨raw.1.mono_set sub,raw.2.1.mono sub,raw.2.2.mono sub⟩

/-- Strict numerical margins at one age. The pre-entry age uses a separate
fixed guard since varying the right endpoint leaves its numerator unchanged. -/
def Strict (C:BootstrapRegimeGeometry.Constants) (B:Constants) (h:Pair q L N hq)
    (te s:ℝ) (Φ:Phases n) (G:Graphs n):Prop:=
  let e:=err B h te Φ G s
  let x:=(diff h te Φ s).1.2.1
  let cost:=epsilon q L n+(eta q L n)^2
  |x|<C.hStar ∧ e.1<2*B.Cw ∧ ‖impulse h te Φ s‖<1 ∧
    e.2.2<2*B.CE*cost*(1+e.1) ∧ e.2.1<2*B.Cθ*cost*(1+e.1) ∧
    (B.sEnt≤s → B.cw/2*epsilon q L n<weight (rate h te n Φ) s*x) ∧ s<B.Csched*(1+ell q L n)

end EulerLean.Patch.BootstrapComparisonRunningErrors
