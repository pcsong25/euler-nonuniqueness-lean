import EulerLean.Patch.BootstrapPositiveStart
import EulerLean.Patch.Lemma58

/-! The two prescribed transitions of an ordinary receiver on one
common interval. Their input is its donor's actual outgoing event.
The upper bounds on elapsed time use the original receiver clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStepDeadlines
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceSectionRadius

theorem first_positive {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hB : B.admissible)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (hSched : BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt ≤ B.Csched) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      let tlim := te+tau q L n*(B.Csched*(1+ell q L n))
      tlim ≤ H → ∃ ts ∈ Ioo te tlim,
        positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
        ∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar := by
  have hRef := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapPositiveDeadline.forced_section h3 C B hU hδ hRef.le hSched,
    BootstrapPositiveStart.eventually_strict h3 C B hv.1.2.2.1 (hB.1.trans hB.2.1) hU hδ] with L hf hs
  intro H te N n hq h hg hn hd
  dsimp only
  intro hend
  obtain ⟨ts,ht,hit,hvalue,hprev⟩ := hf hg hn hd hend
  exact ⟨ts,⟨hs hg hn hd hit,ht.2⟩,hit,hvalue,hprev⟩

theorem before_both {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hB : B.admissible)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (ha : C.δarc ≤ 1/128)
    (hk : 4 ≤ C.c₀*C.Kout)
    (hSched : BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt ≤ B.Csched) :
    ∃ w > (0:ℝ), w < r.Ta ∧ r.Ta+w < C.Tplus ∧ ∀ ε > (0:ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ {H te : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
        Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        let τ := tau q L n
        let tlim := te+τ*(B.Csched*(1+ell q L n))
        tlim+τ*C.Tplus ≤ H →
        ∃ ts ∈ Ioo te tlim, ∃ tout ∈ Ioo ts (ts+τ*(r.Ta+w)),
          positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
          outgoing q L N n H C.hStar C.Rout (tags h)=some tout ∧
          MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
          (∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar) ∧
          radius (centers h 1 n tout) = (d q L n)^2*C.Rout ∧
          |(tout-ts)/τ-r.Ta| < ε ∧
          (∃ g ≥ ((d q L n)^2/τ)*(r.gstar/4), HasDerivAt (fun t => radius (centers h 1 n t)) g tout) ∧
          (∀ t ∈ Icc ts (ts+τ*(r.Ta+w)), radius (centers h 1 n t) = (d q L n)^2*C.Rout → t=tout) ∧
          ∀ turn : ℕ → Circle, Matched C r h H turn →
            ‖centered h 1 n tout-RotationNormalization.rotateConfiguration (turn n) (r.config r.Ta)‖ < ε := by
  obtain ⟨w,hw,hwTa,hwEnd,harc⟩ := lemma_5_8 h3 hv B hU hδ ha hk
  refine ⟨w,hw,hwTa,hwEnd,?_⟩
  intro ε hε
  filter_upwards [first_positive h3 hv B hB hU hδ hSched,harc ε hε] with L hpos hcross
  intro H te N n hq h hg hn hd
  dsimp only
  let τ := tau q L n
  let tlim := te+τ*(B.Csched*(1+ell q L n))
  intro hend
  have hτ : 0 < τ := tau_pos q L n
  have htlim : tlim ≤ H := (le_add_of_nonneg_right (mul_nonneg hτ.le (hv.2.2.1.trans hv.2.2.2.1).le)).trans hend
  obtain ⟨ts,ht,hit,hvalue,hfirst⟩ := hpos hg hn hd htlim
  have hwindow : ts+τ*(r.Ta+w) ≤ H :=
    (add_le_add ht.2.le (mul_le_mul_of_nonneg_left hwEnd.le hτ.le)).trans hend
  have hm := hg.2.2.choose_spec.1
  obtain ⟨tout,htout,hout,hR,hclock,_,_,hjet,hunique⟩ :=
    (hcross hg hn hit _ hm).2 hwindow
  refine ⟨ts,ht,tout,htout,hit,hout,hvalue,hfirst,hR,hclock,hjet,hunique,?_⟩
  intro turn hturn
  obtain ⟨t,_,ht',_,_,hstate,_⟩ := (hcross hg hn hit turn hturn).2 hwindow
  have heq : t=tout := Option.some.inj (ht'.symm.trans hout)
  rwa [heq] at hstate

end EulerLean.Patch.BootstrapStepDeadlines
