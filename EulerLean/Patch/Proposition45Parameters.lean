import EulerLean.Patch.BootstrapReferenceParameters
import EulerLean.Patch.Proposition45

/-! The reference orbit and the impulse allowance in Proposition 4.5 are chosen
before the hierarchy scale, every cutoff and both actual Euler histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Proposition45Parameters
open Set Filter Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 BootstrapReferenceParameters

def conclusion {q L H : ℝ} {N : ℕ} {hq₀ : 1 < q} (C : Constants) (h : Pair q L N hq₀) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) H,
    (∀ n ≤ N, inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t →
      ‖offset q L n (tags h 1) t‖ ≤ C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q)) ∧
    ∀ mode : Fin 2, ‖deriv (reference h mode) t‖ ≤ 32*(Scales.h L)^beta q ∧
      ∀ n ≤ N, (⋃ i : Fin 4, SourceEssentialSupport.essentialSupport (tags h mode n i t)) ⊆
        Metric.ball (reference h mode t+(R L n : Plane)) (C.δloc*R L n/2)

theorem exists_parameters {q δloc hStar δstar ε : ℝ} (hq : 3 ≤ q)
    (hlo : 0 < δloc) (hloMax : δloc < 1/64) (hU : 0 < hStar) (hUmax : 2*hStar ≤ 1/16)
    (hδ : 0 < δstar) (hδmax : δstar ≤ 1/16) (hε : 0 < ε) (hεmax : ε ≤ 1/16)
    (K : ℝ) (hK : max 1024 (4096/ε) ≤ K) :
    ∃ (r : Reference) (cstar δarc Tplus : ℝ), 0 < cstar ∧ cstar ≤ 1/8 ∧
      0 < δarc ∧ δarc ≤ 1/128 ∧ r.Ta < Tplus ∧
      ∀ Crot Carc Cpair CV CA A CW BRef : ℝ,
        0 < Crot → 0 < Carc → 0 < Cpair → 0 < CV → 0 < CA → 0 < CW → 0 < BRef →
        let Cχ := max A (512*(2*32*K+12+2*32))
        let C := constants δloc hStar δstar cstar δarc K Tplus ε Crot Carc Cpair CV CA Cχ CW BRef
        A ≤ C.Cχ ∧ r.valid C ∧ ∀ v : VortexState,
          ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H ψ : ℝ}
            {B : BootstrapRegimeComparison.Constants}, Regime C B r h H →
              Prepared h C.BRef v ψ → conclusion (H := H) C h := by
  obtain ⟨r,cstar,δarc,Tplus,hc,hcMax,hda,hdaMax,hT,hvalid⟩ :=
    exists_reference hlo hloMax hU hUmax hδ hδmax hε hεmax K hK
  refine ⟨r,cstar,δarc,Tplus,hc,hcMax,hda,hdaMax,hT,?_⟩
  intro Crot Carc Cpair CV CA A CW BRef hCr hCa hCp hCV hCA hCW hB
  let Cχ := max A (512*(2*32*K+12+2*32))
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1024) ((le_max_left _ _).trans hK)
  have hχ : (512*(2*32*K+12+2*32)) ≤ Cχ := le_max_right _ _
  have hχpos : 0 < Cχ := lt_of_lt_of_le (by positivity) hχ
  obtain ⟨hv,hcone⟩ := hvalid Crot Carc Cpair CV CA Cχ CW BRef hCr hCa hCp hCV hCA hχpos hCW hB
  exact ⟨le_max_left _ _,hv,fun v => Proposition45.eventually_all_cutoffs hq hv hdaMax hcone hχ v⟩

end EulerLean.Patch.Proposition45Parameters
