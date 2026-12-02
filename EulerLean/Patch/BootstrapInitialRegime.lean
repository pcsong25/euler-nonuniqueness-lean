import EulerLean.Patch.BootstrapInitialGeometry
import EulerLean.Patch.BootstrapInitialComparison
import EulerLean.Patch.BootstrapReferenceParameters
import EulerLean.Patch.OriginalProposition67Global

/-! Realization of the time-zero regime in Proposition 4.6. Every quiet
shooting parameter and every original top rotation give actual bounded
Euler histories. Their geometric and weighted guards hold at the same
initial endpoint before any ordinary section has been crossed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialRegime
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapReferenceParameters
open scoped ENNReal

theorem exists_pair {q L B ψ : ℝ} {N : ℕ} (hq : 1 < q) (v : VortexState)
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) :
    ∃ h : Pair q L N hq, (∀ (j : Fin (N+1)) (i : Fin 4),
      h.initialCenters 0 j i = QuietHierarchyEulerParameterFamily.centers q L B p (j,i) ∧
      h.initialCenters 1 j i = TriggeredHierarchyInitialData.centers q L B p v ψ (j,i)) ∧
      ∀ mode, BoundedEulerCanonicalWindow.Regular (h.evolution mode) := by
  let c (mode : Fin 2) (n : ℕ) (i : Fin 4) : Plane :=
    if hn : n < N+1 then
      if mode = 0 then QuietHierarchyEulerParameterFamily.centers q L B p (⟨n,hn⟩,i)
      else TriggeredHierarchyInitialData.centers q L B p v ψ (⟨n,hn⟩,i)
    else 0
  choose e hE using fun mode => BoundedEulerCanonicalWindow.exists_regular q hq
    (OriginalFiniteDiskNorms.mem_finite q L (N+1) (c mode) 1)
    (OriginalFiniteDiskNorms.mem_finite q L (N+1) (c mode) ⊤)
    (OriginalProposition67Global.compact_finiteDatum q L (N+1) (c mode))
  refine ⟨⟨c,e⟩,fun j i => ?_,fun mode => (hE mode).1⟩
  change c 0 j i = _ ∧ c 1 j i = _
  simp only [c,dif_pos j.isLt,if_true,one_ne_zero,if_false,and_self]

theorem eventually_zero {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (hpatch : ∀ st, 1 ≤ C.patchAllowance st) {B : BootstrapRegimeComparison.Constants} (hadm : B.admissible) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {ψ : ℝ},
      Prepared h C.BRef (r.orbit r.Ta) ψ → Regime C B r h 0 := by
  have hB := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapInitialGeometry.eventually_geometry h3 hv hpatch,
    ReferenceBox.eventually_all_small h3 hB.le (show (0:ℝ)<1/16 by norm_num),eventually_ge_atTop (Real.log 8)]
    with L hg hw hL
  intro N hq₀ h ψ hp
  exact ⟨h3,hv,fun _ => Circle.exp ψ,BootstrapInitialSections.matched hv hp h3,hg hp,
    BootstrapInitialComparison.comparison hp h3 hL hv.1 hadm (fun n => (hw.2 n).le)⟩

def Realized (q L : ℝ) (C : Constants) (B : BootstrapRegimeComparison.Constants) (r : Reference) : Prop :=
  ∀ {hq₀ : 1 < q} (N : ℕ) (p : QuietHierarchyEulerParameterFamily.Parameters q L C.BRef N) (ψ : ℝ),
    ∃ h : Pair q L N hq₀, (∀ (j : Fin (N+1)) (i : Fin 4),
      h.initialCenters 0 j i = QuietHierarchyEulerParameterFamily.centers q L C.BRef p (j,i) ∧
      h.initialCenters 1 j i = TriggeredHierarchyInitialData.centers q L C.BRef p (r.orbit r.Ta) ψ (j,i)) ∧
      (∀ mode, BoundedEulerCanonicalWindow.Regular (h.evolution mode)) ∧ Regime C B r h 0

theorem exists_initial {q δloc hStar δstar ε : ℝ} (h3 : 3 ≤ q) (hlo : 0 < δloc) (hloMax : δloc < 1/64)
    (hU : 0 < hStar) (hUmax : 2*hStar ≤ 1/16) (hδ : 0 < δstar) (hδmax : δstar ≤ 1/16)
    (hε : 0 < ε) (hεmax : ε ≤ 1/16) (K : ℝ) (hK : max 1024 (4096/ε) ≤ K) :
    ∃ (r : Reference) (cstar δarc Tplus : ℝ), 0 < cstar ∧ cstar ≤ 1/8 ∧ 0 < δarc ∧ δarc ≤ 1/128 ∧
      r.Ta < Tplus ∧ ∀ Crot Carc Cpair CV CA Cχ CW BRef : ℝ, 1 ≤ Crot → 1 ≤ Carc → 1 ≤ Cpair →
      0 < CV → 0 < CA → 0 < Cχ → 0 < CW → 0 < BRef → ∀ B : BootstrapRegimeComparison.Constants,
      B.admissible → let C := constants δloc hStar δstar cstar δarc K Tplus ε Crot Carc Cpair CV CA Cχ CW BRef
      r.valid C ∧ ∀ᶠ L : ℝ in atTop, Realized q L C B r := by
  obtain ⟨r,c,δ,T,hc,hc₁,hd,hd₁,hT,hall⟩ := exists_reference hlo hloMax hU hUmax hδ hδmax hε hεmax K hK
  refine ⟨r,c,δ,T,hc,hc₁,hd,hd₁,hT,?_⟩
  intro Crot Carc Cpair CV CA Cχ CW BRef hCr hCa hCp hCV hCA hCχ hCW hB B hadm
  obtain ⟨hv,_⟩ := hall Crot Carc Cpair CV CA Cχ CW BRef (zero_lt_one.trans_le hCr) (zero_lt_one.trans_le hCa)
    (zero_lt_one.trans_le hCp) hCV hCA hCχ hCW hB
  refine ⟨hv,?_⟩
  filter_upwards [eventually_zero h3 hv (fun st => by cases st <;> assumption) hadm] with L hreg
  intro hq₀ N p ψ
  obtain ⟨h,he,hr⟩ := exists_pair (ψ:=ψ) hq₀ (r.orbit r.Ta) p
  exact ⟨h,he,hr,hreg ⟨p,he⟩⟩

end EulerLean.Patch.BootstrapInitialRegime
