import EulerLean.Patch.BootstrapMacroConfinement
import EulerLean.Patch.BootstrapPairImpulseConfinement

/-! Proposition 4.5 on the original common stopped interval. The pair
impulse, point-reference speed and strict containment of the union of the
four transported disks use one hierarchy scale before every cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Proposition45
open Set Filter Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1

theorem eventually_all_cutoffs {q : ℝ} (hq : 3 ≤ q) {C : Constants} {r : Reference}
    (hv : r.valid C) (hδ : C.δarc ≤ 1/128) (hcone : 4 ≤ C.c₀*C.Kout)
    (hχ : 512*(2*C.C₀*C.Kout+12+2*C.C₀) ≤ C.Cχ) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H ψ : ℝ}
      {B : BootstrapRegimeComparison.Constants}, Regime C B r h H → Prepared h C.BRef v ψ →
      ∀ t ∈ Icc (0 : ℝ) H,
        (∀ n ≤ N, inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t →
          ‖offset q L n (tags h 1) t‖ ≤ C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q)) ∧
        ∀ mode : Fin 2, ‖deriv (reference h mode) t‖ ≤ 32*(Scales.h L)^beta q ∧
          ∀ n ≤ N, (⋃ i : Fin 4, SourceEssentialSupport.essentialSupport (tags h mode n i t)) ⊆
            Metric.ball (reference h mode t+(R L n : Plane)) (C.δloc*R L n/2) := by
  filter_upwards [BootstrapMacroConfinement.eventually_all_cutoffs hq hv hδ hcone v,
    BootstrapPairImpulseConfinement.eventually_all_cutoffs hq hv.1 hδ hcone hχ] with L hmacro himpulse
  intro N hq₀ h H ψ B hreg hprepared t ht
  refine ⟨fun n hn => himpulse hreg n hn t ht,fun mode => ?_⟩
  have hz := hmacro hreg hprepared mode ht
  exact ⟨hz.1,fun n hn => iUnion_subset (hz.2 n hn)⟩

end EulerLean.Patch.Proposition45
