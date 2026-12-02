import EulerLean.Patch.BootstrapChartClock
import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.SelectedTriggeredLevelErrorSmallC1

/-! The signed state, actual donor and native clocks at an ordinary
positive section. All earlier times remain chart times on this prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPositiveSection
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1 SelectedTriggeredLevelErrorSmallHelper
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem chart_before {n : ℕ} (hn : n < N) {ts : ℝ}
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) {t : ℝ} (ht : t ≤ ts) :
    inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t := by
  exact Or.inr ⟨hn,fun v hv => (Option.some.inj (hit.symm.trans hv)) ▸ ht⟩

theorem donor {n : ℕ} (hg : Regime C B r h H) (hn : n < N) {ts : ℝ}
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) :
    ∃ te ∈ Icc (0:ℝ) H, outgoing q L N (n+1) H C.hStar C.Rout (tags h) = some te ∧
      ts ∈ Icc te H ∧ MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts = C.hStar ∧
      (∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t ≠ C.hStar) ∧
      (ts-te)/tau q L n ≤ B.Csched*(1+ell q L n) := by
  obtain ⟨h3,_,_,_,geom,comp⟩ := hg
  have heq := (ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h)).1
  cases hout : outgoing q L N (n+1) H C.hStar C.Rout (tags h) with
  | none => rw [heq,hout] at hit; cases hit
  | some te =>
    have ht := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) geom.1.1 (tags h)
      (N-(n+1))).2 te (by simpa only [outgoing,if_pos (show n+1 ≤ N from hn)] using hout)
    obtain ⟨hs,hD,hfirst⟩ := (BootstrapFiniteSections.positive_iff h h3 geom.1 hn hout).mp hit
    obtain ⟨Φ,G,hAt⟩ := comp.2 n hn
    have hcomp := hAt te ts ⟨ht.1.trans hs.1,hs.2⟩ ⟨hn,hout,hs.1,chart_before hn hit le_rfl⟩
    exact ⟨te,ht,rfl,hs,hD,hfirst,hcomp.2.2.2.2.2.2.2.2.2.2.2.1⟩

def error (q L : ℝ) (C : Constants) (n : ℕ) (t : ℝ) : ℝ :=
  stateError q L C.BRef (2*C.CA) (2*C.CV) (2*C.Cχ) n t

theorem pointwise (hg : Regime C B r h H) {n : ℕ} (hn : n < N) {ts t : ℝ}
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) (ht : t ∈ Icc 0 ts) :
    let μ := tags h 1
    |action q L n μ t-1| ≤ error q L C n t ∧ |stable q L n μ t| ≤ error q L C n t ∧
      ‖offset q L n μ t‖ ≤ error q L C n t ∧ |unstable q L n (tags h 0) t| ≤ error q L C n t := by
  obtain ⟨_,_,_,hs,_,_,_⟩ := donor hg hn hit
  obtain ⟨_,hv,_,_,geom,_⟩ := hg
  have hT : t ∈ Icc 0 H := ⟨ht.1,ht.2.trans hs.2⟩
  obtain ⟨_,hV,hA,hχ,_⟩ := (geom.2.2 1 n hn.le t hT).2.2.2.2.1 (chart_before hn hit ht.2)
  have hQ := ((geom.2.2 0 n hn.le t hT).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,hCχ,_,hB,_,_,_⟩ := hv.1
  dsimp only
  simp only [error,stateError,abs_of_pos hB,abs_of_pos (mul_pos (by norm_num : 0<(2:ℝ)) hCV),
    abs_of_pos (mul_pos (by norm_num : 0<(2:ℝ)) hCA),abs_of_pos (mul_pos (by norm_num : 0<(2:ℝ)) hCχ)]
  exact ⟨hA.trans (le_max_left _ _),
    hV.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hχ.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hQ.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem exit_unstable (hg : Regime C B r h H) {n : ℕ} (hn : n < N) {ts : ℝ}
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) :
    |unstable q L n (tags h 1) ts-C.hStar| ≤ error q L C n ts := by
  obtain ⟨_,ht,_,hs,hD,_,_⟩ := donor hg hn hit
  change unstable q L n (tags h 1) ts-unstable q L n (tags h 0) ts = _ at hD
  rw [show unstable q L n (tags h 1) ts-C.hStar=unstable q L n (tags h 0) ts by linarith only [hD]]
  exact (pointwise hg hn hit ⟨ht.1.trans hs.1,le_rfl⟩).2.2.2

theorem eventually_error {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      0 ≤ error q L C n t ∧ error q L C n t < ε ∧ |M| * error q L C n t < ε := by
  obtain ⟨A,_,hA⟩ := exists_threshold h3 C.BRef (2*C.CA) (2*C.CV) (2*C.Cχ) M hε
  exact eventually_atTop.mpr ⟨A,hA⟩

end EulerLean.Patch.BootstrapPositiveSection
