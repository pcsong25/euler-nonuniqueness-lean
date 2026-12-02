import EulerLean.Patch.BootstrapRegimeComparison
import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Vortex.SourceSectionRadius

/-!
# Definition 4.1, common bootstrap regime

The reference orbit starts on the positive saddle branch. Each ordinary
arc uses the rotation measured at the actual positive crossing. The
finest triggered rotation comes from its prepared initial state. The
geometry and the weighted comparison share the same two finite Euler
histories, scale, physical time interval, and ordered first sections.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Definition41

open Set MeasureTheory Euler Vortex Scales ConfigurationField
open BootstrapFinitePair BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1

structure Reference where
  orbit : ℝ → VortexState
  Ta : ℝ
  extension : ℝ
  Cstar : ℝ
  gstar : ℝ
  baseDirection : Circle

def Reference.config (r : Reference) (s : ℝ) : Configuration :=
  centralState (r.orbit s).1 (r.orbit s).2

def chartParameters (C : BootstrapRegimeGeometry.Constants) (p : FullChartSmooth.Parameters) : Prop :=
  |p.1.2.1| ≤ 2*C.hStar ∧ |p.1.2.2| ≤ C.δstar ∧ |p.1.1-1| ≤ C.δstar ∧ ‖p.2.2‖ ≤ C.δstar

def cone (e : Circle) (ε : ℝ) (x : Plane) : Prop :=
  |inner ℝ x (perp (e : Plane))| ≤ ε*inner ℝ x (e : Plane)

theorem chart_margins {C : BootstrapRegimeGeometry.Constants} (hU : 2*C.hStar ≤ 1/16)
    (hδ : C.δstar ≤ 1/16) (hc : C.cstar ≤ 1/8) {M : ℝ} (hM : 4 ≤ M)
    {p : FullChartSmooth.Parameters} (hp : chartParameters C p) :
    p ∈ FullChartSmooth.domain ∧ lambda/2 ≤ coordinateRate p.1 ∧
      (∀ i j : Fin 4, i ≠ j → 4*C.cstar ≤ ‖FullChartSmooth.inverseConfiguration p i-FullChartSmooth.inverseConfiguration p j‖) ∧
      ∀ i j : Fin 4, ‖FullChartSmooth.inverseConfiguration p i-FullChartSmooth.inverseConfiguration p j‖ ≤ M := by
  obtain ⟨hu,hv,ha,hx⟩ := hp
  have hu' := hu.trans hU
  have hv' := hv.trans hδ
  have ha' := ha.trans hδ
  have hbox : p.1 ∈ smallSaddleBox := by
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha'
    exact ⟨⟨by linarith, by linarith⟩, by simpa only [mem_Icc, neg_div] using abs_le.mp hu',
      by simpa only [mem_Icc, neg_div] using abs_le.mp hv'⟩
  have hg := CenteredGeometry.source_box_geometry _ _ _ p.2.1 p.2.2 ha' hu' hv' (hx.trans hδ)
  refine ⟨⟨smallSaddleBox_subset_inverseSaddleDomain hbox, mem_univ _⟩,
    SourceSaddleRateLowerBound.lambda_half_le _ _ _ ha' hu' hv', fun i j hij => ?_, fun i j => ?_⟩
  · exact (show 4*C.cstar ≤ 1/2 by linarith).trans (hg.2.2 i j hij)
  · exact (norm_sub_le _ _).trans ((add_le_add (hg.2.1 i) (hg.2.1 j)).trans (by linarith))

/-- The margins of the fixed isolated orbit and the rotation-saturated
small chart. The isolated first section is fixed before any Euler events. -/
def Reference.valid (r : Reference) (C : BootstrapRegimeGeometry.Constants) : Prop :=
  C.positive ∧ 0 < r.extension ∧ 0 < r.Ta ∧ r.Ta < C.Tplus ∧ 0 < r.Cstar ∧ 0 < r.gstar ∧
    FixedPositiveReferenceArcHelper.IncomingReferenceData C.hStar r.extension r.orbit ∧
    SourceSectionRadius.radius (r.config r.Ta) = C.Rout ∧
    (∀ s ∈ Ico (0 : ℝ) r.Ta, SourceSectionRadius.radius (r.config s) < C.Rout) ∧
    SourceSectionRadius.rate (r.config r.Ta) = r.gstar ∧
    (r.baseDirection : Plane) = OutgoingAsymptotics.outDirection (fun s => r.orbit (r.Ta+s)) ∧
    (∀ p, chartParameters C p → p ∈ FullChartSmooth.domain ∧ lambda/2 ≤ coordinateRate p.1 ∧
      (∀ i j : Fin 4, i ≠ j → 4*C.cstar ≤ ‖FullChartSmooth.inverseConfiguration p i-FullChartSmooth.inverseConfiguration p j‖) ∧
      ∀ i j : Fin 4, ‖FullChartSmooth.inverseConfiguration p i-FullChartSmooth.inverseConfiguration p j‖ ≤ r.Cstar) ∧
    (∀ y : Configuration, Metric.infDist y (SourceArcSetGeometry.arcSet C.Tplus r.config) ≤ 2*C.δarc →
      (∀ i j : Fin 4, i ≠ j → 2*C.cstar ≤ ‖y i-y j‖) ∧ (∀ i j : Fin 4, ‖y i-y j‖ ≤ 2*r.Cstar) ∧
      (|SourceSectionRadius.radius y-C.Rout| ≤ C.δarc → r.gstar/2 ≤ SourceSectionRadius.rate y)) ∧
    let z := r.config r.Ta
    let y := GeneralPairs.q z
    let v := -kernel (GeneralPairs.d₁ z)+kernel (GeneralPairs.d₂ z)
    let e := r.baseDirection
    4*C.c₀*C.Kout ≤ inner ℝ y (e : Plane) ∧ 4*C.c₀ ≤ inner ℝ v (e : Plane) ∧
    ‖y‖/C.Kout ≤ C.C₀/4 ∧ ‖v‖ ≤ C.C₀/4 ∧ cone e (C.ε₀/4) y ∧ cone e (C.ε₀/4) v ∧
    C.ε₀ < min ‖GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ z‖/8

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def Matched (C : BootstrapRegimeGeometry.Constants) (r : Reference)
    (h : Pair q L N hq) (H : ℝ) (turn : ℕ → Circle) : Prop :=
  centered h 1 N 0 = RotationNormalization.rotateConfiguration (turn N) (r.config r.Ta) ∧
    (∀ n < N, ∀ ts, positive q L N n H C.hStar C.Rout (tags h) = some ts →
      let γ := (axes q L n (tags h 1) ts).1
      ∃ θ : ℝ, γ = Reconstruction.fromSaddle (Intrinsic.A γ.1 γ.2) (ActualSaddle.U γ.1 γ.2)
        (ActualSaddle.V γ.1 γ.2) θ ∧ turn n = Circle.exp θ) ∧
    ∀ n ≤ N, ∀ te, outgoing q L N n H C.hStar C.Rout (tags h) = some te →
      let z := centers h 1 n te
      C.ε₀ < min ‖GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ z‖/(8*d q L n)

/-- The regime on a common stopped interval. All adjustable bounds,
including the initialized signed lower bound, concern these actual tags. -/
def Regime (C : BootstrapRegimeGeometry.Constants) (B : BootstrapRegimeComparison.Constants)
    (r : Reference) (h : Pair q L N hq) (H : ℝ) : Prop :=
  3 ≤ q ∧ r.valid C ∧ ∃ turn : ℕ → Circle, Matched C r h H turn ∧
    BootstrapRegimeGeometry.Geometry C h H r.orbit (fun n => turn n*r.baseDirection) ∧
    BootstrapRegimeComparison.Comparison C B h H

theorem patch_at_every_time {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} {H : ℝ} (hB : Regime C B r h H)
    (mode : Fin 2) {n : ℕ} (hn : n ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin 4) :
    ∃ st : Stage, inStage q L N n H C.hStar C.Rout (tags h) mode st t ∧
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h mode n i t) ≤
        2*C.patchAllowance st := by
  obtain ⟨_, _, turn, _, hg, _⟩ := hB
  exact BootstrapRegimeGeometry.all_stage_quantity hg mode hn ht i

theorem finest_stage {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} {H : ℝ} (hB : Regime C B r h H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ∃ e : Circle, BootstrapRegimeGeometry.PairBounds C h e N 0 t ∧
      ∀ i : Fin 4, SourceEssentialSupport.essentialSupport (tags h 1 N i t) ⊆
        Metric.ball (CorrectedEnergyStatic.center (tags h 1 N i t)) (BootstrapRegimeGeometry.pairRadius h N 0 * d q L N) := by
  obtain ⟨_, _, turn, _, hg, _⟩ := hB
  have hs := top_pair (q := q) (L := L) (H := H) (hStar := C.hStar) (Rout := C.Rout) N (tags h) ht.1
  exact ⟨_, (hg.2.2 1 N le_rfl t ht).2.2.2.2.2.2 hs.2.2.1 0 hs.2.1⟩

end EulerLean.Patch.Definition41
