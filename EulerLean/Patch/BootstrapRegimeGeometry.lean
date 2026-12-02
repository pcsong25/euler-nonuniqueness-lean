import EulerLean.Patch.BootstrapFinitePair
import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.OriginalFixedOrdinaryArcFamily

/-!
# Geometric conditions in the common bootstrap regime

All inequalities use the same physical prefix, signs and finite histories.
The compact stages use the chart separation radius. The pair stage uses
the smaller physical pair length at its actual outgoing entry. The
rotation defect is integrated from physical time zero in the original
interaction units, also on an interval that ends at a change of stage.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRegimeGeometry
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1
open SourceNormalizationJetsC1
open scoped ENNReal

structure Constants where
  δloc : ℝ
  hStar : ℝ
  δstar : ℝ
  cstar : ℝ
  δarc : ℝ
  Kout : ℝ
  Tplus : ℝ
  Crot : ℝ
  Carc : ℝ
  Cpair : ℝ
  CV : ℝ
  CA : ℝ
  Cχ : ℝ
  CW : ℝ
  BRef : ℝ
  c₀ : ℝ
  C₀ : ℝ
  ε₀ : ℝ

def Constants.positive (C : Constants) : Prop :=
  0 < C.δloc ∧ C.δloc < 1/64 ∧ 0 < C.hStar ∧ 0 < C.δstar ∧ 0 < C.cstar ∧
  0 < C.δarc ∧ 0 < C.Kout ∧ 0 < C.Tplus ∧ 0 < C.Crot ∧ 0 < C.Carc ∧ 0 < C.Cpair ∧
  0 < C.CV ∧ 0 < C.CA ∧ 0 < C.Cχ ∧ 0 < C.CW ∧ 0 < C.BRef ∧ 0 < C.c₀ ∧ 0 < C.C₀ ∧ 0 < C.ε₀

def Constants.Rout (C : Constants) : ℝ := 8 * C.Kout^2

def Constants.patchAllowance (C : Constants) : Stage → ℝ
  | .chart => C.Crot
  | .arc => C.Carc
  | .pair => C.Cpair

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def pairRadius (h : Pair q L N hq) (n : ℕ) (t : ℝ) : ℝ :=
  let b := BootstrapFinitePair.centers h 1 n t
  min ‖GeneralPairs.d₁ b‖ ‖GeneralPairs.d₂ b‖ / (64 * d q L n)

def rotationDefect (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (s : ℝ) : ℝ :=
  let τ := tau q L n
  let dₙ := d q L n
  let μ := tags h mode n
  let ν := SourceNormalizationExteriorC1.components 0 τ dₙ μ
  let V := ClusterVarianceDynamics.exteriorField strength ν
    (velocity 0 τ dₙ (fun t => canonicalVelocity ((h.evolution mode).vorticity t)))
  let O := fun v => τ * SourceActionRotationC0.rotation τ dₙ μ (time 0 τ v)
  PrescribedExteriorTransport.sourceDefect strength ν V
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s

def InChart (C : Constants) (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (t : ℝ) : Prop :=
  let γ := axes q L n (tags h mode) t
  (∃ p : FullChartSmooth.Parameters, p ∈ FullChartSmooth.domain ∧ γ = FullChartSmooth.inverseTuple p) ∧
    unstable q L n (tags h mode) t = ActualSaddle.U γ.1.1 γ.1.2 ∧
    stable q L n (tags h mode) t = ActualSaddle.V γ.1.1 γ.1.2 ∧
    |ActualSaddle.U γ.1.1 γ.1.2| ≤ 2*C.hStar ∧ |ActualSaddle.V γ.1.1 γ.1.2| ≤ C.δstar ∧
    |Intrinsic.A γ.1.1 γ.1.2-1| ≤ C.δstar ∧ ‖γ.2‖ ≤ C.δstar

def ChartBounds (C : Constants) (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (t : ℝ) : Prop :=
  let μ := tags h mode
  let bₙ := tau q L n * (Scales.h L)^beta q + (eta q L n)^2
  InChart C h mode n t ∧ |stable q L n μ t| ≤ 2*C.CV*bₙ ∧
    |action q L n μ t-1| ≤ 2*C.CA*((Scales.h L)^beta q+(eta q L n)^2/tau q L n)*t ∧
    ‖offset q L n μ t‖ ≤ 2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q) ∧
    (mode = 0 → |unstable q L n μ t| ≤ C.BRef*bₙ) ∧
    IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
    (∫ s in 0..t/tau q L n, rotationDefect h mode n s) ≤ 2*C.CW

def ArcBounds (C : Constants) (h : Pair q L N hq) (ref : ℝ → VortexState) (n : ℕ) (te t : ℝ) : Prop :=
  let z := centered h 1 n t
  Metric.infDist z (SourceArcSetGeometry.arcSet C.Tplus (fun s => centralState (ref s).1 (ref s).2)) ≤ 2*C.δarc ∧
    (t-te)/tau q L n ∈ Icc 0 C.Tplus ∧
    ‖offset q L n (tags h 1) t‖ ≤ 2*C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)

def PairBounds (C : Constants) (h : Pair q L N hq) (e : Circle) (n : ℕ) (tout t : ℝ) : Prop :=
  let b := BootstrapFinitePair.centers h 1 n
  let y := GeneralPairs.q (b t)
  let dₙ := d q L n
  let len := C.Kout*dₙ + (Gamma q L n/dₙ)*(t-tout)
  C.c₀*len ≤ inner ℝ y (e : Plane) ∧ ‖y‖ ≤ C.C₀*len ∧
    |inner ℝ y (perp (e : Plane))| ≤ C.ε₀*inner ℝ y (e : Plane) ∧
    ‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖ ≤ C.ε₀*dₙ ∧
    ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖ ≤ C.ε₀*dₙ ∧
    ‖offset q L n (tags h 1) t‖ ≤ 2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q)

def Geometry (C : Constants) (h : Pair q L N hq) (H : ℝ) (ref : ℝ → VortexState)
    (direction : ℕ → Circle) : Prop :=
  H ∈ Icc (0 : ℝ) 1 ∧ C.positive ∧
  ∀ mode : Fin 2, ∀ n ≤ N, ∀ t ∈ Icc (0 : ℝ) H,
    let μ := tags h mode n
    let dₙ := d q L n
    let age := t/tau q L n
    let pos := positive q L N n H C.hStar C.Rout (tags h)
    let out := outgoing q L N n H C.hStar C.Rout (tags h)
    let atStage := inStage q L N n H C.hStar C.Rout (tags h) mode
    age ≤ (eta q L n)^(-1/2 : ℝ) ∧
    (∀ i : Fin 4, SourceEssentialSupport.essentialSupport (μ i t) ⊆
      Metric.ball (reference h mode t + (R L n : Plane)) (C.δloc * R L n)) ∧
    (∀ st : Stage, atStage st t → ∀ i : Fin 4,
      BootstrapPatchQuantity.quantity dₙ (eta q L n) age (μ i t) ≤ 2*C.patchAllowance st) ∧
    ((atStage .chart t ∨ atStage .arc t) → ∀ i : Fin 4,
      SourceEssentialSupport.essentialSupport (μ i t) ⊆ Metric.ball (center (μ i t)) ((C.cstar/32)*dₙ)) ∧
    (atStage .chart t → ChartBounds C h mode n t) ∧
    (atStage .arc t → ∀ te, pos = some te → ArcBounds C h ref n te t) ∧
    (atStage .pair t → ∀ to_, out = some to_ →
      PairBounds C h (direction n) n to_ t ∧ ∀ i : Fin 4,
      SourceEssentialSupport.essentialSupport (μ i t) ⊆ Metric.ball (center (μ i t)) (pairRadius h n to_ * dₙ))

theorem all_stage_quantity {C : Constants} {h : Pair q L N hq} {H : ℝ}
    {ref : ℝ → VortexState} {e : ℕ → Circle} (hg : Geometry C h H ref e)
    (mode : Fin 2) {n : ℕ} (hn : n ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin 4) :
    ∃ st : Stage, inStage q L N n H C.hStar C.Rout (tags h) mode st t ∧
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h mode n i t) ≤
        2*C.patchAllowance st := by
  obtain ⟨st, hst⟩ := covers (q := q) (L := L) (H := H) (hStar := C.hStar) (Rout := C.Rout)
    hn (tags h) mode ht.1
  exact ⟨st, hst, (hg.2.2 mode n hn t ht).2.2.1 st hst i⟩

end EulerLean.Patch.BootstrapRegimeGeometry
