import EulerLean.Patch.BootstrapOriginalStepComparison
import EulerLean.Patch.BootstrapObservedStep
import EulerLean.Patch.BootstrapGrowthComparisonChoice
import EulerLean.Patch.BootstrapStrictAuxiliaryGuards

/-! Proposition 5.1 for the two finite unforced Euler evolutions on a common
stopped interval. One set of charts and one measured adjacent line give the
signed growth and the auxiliary bounds before the first positive crossing.
The conclusions at an observed outgoing section also apply if the physical
interval ends there. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapScatteringDirection SourceNormalizationJetsC1 SourceSectionRadius
open BootstrapGrowthComparisonChoice

namespace Proposition51

def Chart {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (h:Pair q L N hq)
    (n:ℕ) (H te S:ℝ) : Prop :=
  0≤S ∧ time te (tau q L n) S≤H ∧ inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S)

def Tracks {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  ∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)

theorem retained {q L H te:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq} (hg:Regime C B r h H) (hn:n<N)
    (hit:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te):
    ∃(Φ:Phases n) (G:Graphs n),∀S:ℝ,Chart C h n H te S → Tracks C B h n Φ G te S := by
  obtain ⟨Φ,G,at_time⟩:=hg.2.2.choose_spec.2.2.2 n hn
  refine ⟨Φ,G,?_⟩
  intro S hS s hs
  have he:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hit).1
  have hτ:0≤tau q L n:=(tau_pos q L n).le
  have hstart:te≤time te (tau q L n) s:=le_add_of_nonneg_right (mul_nonneg hτ hs.1)
  have hend:time te (tau q L n) s≤time te (tau q L n) S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
  exact at_time te _ ⟨he.trans hstart,hend.trans hS.2.1⟩ ⟨hn,hit,hstart,
    BootstrapCoarserCharts.charts_on_prefix hS.2.2 le_rfl hend 1⟩

def Step {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (r:Reference) (n:ℕ) (H te P A M Z Cz Cevt tol:ℝ) : Prop :=
  let τ:=tau q L n
  let deadline:=te+τ*(B.Csched*(1+ell q L n))
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  (∃(Φ:Phases n) (G:Graphs n),∀S:ℝ,Chart C h n H te S → Tracks C B h n Φ G te S ∧
    BootstrapStrictAuxiliaryGuards.Bounds C B h A M Cevt (min tol (1/2)) n Φ G te S ∧
    (ζ≤Z → ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
      BootstrapOriginalStepComparison.Prefix h r B B.cw B.Cw B.sEnt te S θ Φ G)) ∧
  (deadline≤H → ∃ts∈Ioo te deadline,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
    ∀t∈Ico te ts,MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar) ∧
  (deadline+τ*C.Tplus≤H → ∃ts∈Ioo te deadline,∃tout∈Ioo ts (ts+τ*C.Tplus),
    positive q L N n H C.hStar C.Rout (tags h)=some ts ∧ outgoing q L N n H C.hStar C.Rout (tags h)=some tout ∧
    ∃g≥(d q L n)^2/τ*(r.gstar/4),HasDerivAt (fun t=>radius (centers h 1 n t)) g tout) ∧
  ∀tout:ℝ,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → BootstrapObservedStep.Laws C B h r n H te tout P Z Cz tol

end Proposition51

theorem Proposition51.on_leading {cw Cw ent:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent)
    (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent):
    ∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → C.cstar=1/8 →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Cz>0,let B:=comparison C hκ hκmax cw Cw ent A
    B.admissible ∧ BootstrapPositiveDeadline.coefficient C.hStar cw ent≤B.Csched ∧
    ∀P:ℝ,∀Cevt≥(1:ℝ),∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      Proposition51.Step C B h r n H te P A M Z Cz Cevt tol := by
  intro κ hκ hκmax q h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨A,hA,M,hM,aux⟩:=BootstrapStrictAuxiliaryGuards.eventually_on_prefix hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨J,_,Zs,hZs,grow⟩:=BootstrapOriginalStepComparison.on_leading hent supply hκ hκmax h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,Zo,hZo,observe⟩:=BootstrapObservedStep.eventually_observed hκ hκmax h3 C r hr hOut hu hδ ha hk
  let Z:=min Zs Zo
  let B:=comparison C hκ hκmax cw Cw ent A
  obtain ⟨hB,hcap⟩:=admissible C hr.1 hκ hκmax hcw hCw hent hA
  refine ⟨A,hA,M,hM,Z,lt_min hZs hZo,Cz,hCz,hB,hcap,?_⟩
  intro P Cevt hEvt tol htol
  have he:0<min tol (1/2:ℝ):=lt_min htol (by norm_num)
  filter_upwards [grow B hB hcs rfl rfl hcap P tol htol,observe B hB hcs rfl rfl P tol htol,
    aux B hB rfl rfl Cevt hEvt (min tol (1/2)) he,BootstrapStepDeadlines.first_positive h3 hr B hB hu hδ hcap]
    with L grow observe aux first
  intro N n hq h H te hg data hz gap hn hit
  obtain ⟨Φ,G,charts⟩:=Proposition51.retained hg hn hit
  obtain ⟨hprefix,_,both⟩:=grow hg data hz gap hn hit
  refine ⟨⟨Φ,G,?_⟩,first hg hn hit,?_,?_⟩
  · intro S hS
    have hats:=charts S hS
    exact ⟨hats,aux hg hz data.1 hn hit hS.1 hS.2.1 hS.2.2 hats,
      fun near=>hprefix Φ G hS.1 hS.2.1 hS.2.2 hats (near.trans (min_le_left ..))⟩
  · intro hend
    obtain ⟨ts,hs,tout,ht,pos,out,_,_,_,jet,_⟩:=both hend
    exact ⟨ts,hs,tout,ht,pos,out,jet⟩
  · intro tout out
    obtain ⟨ts,hs,pos,val,rad,flight,point,angle,patch,law⟩:=observe hg data hz gap hn hit out
    exact ⟨ts,hs,pos,val,rad,flight,point,angle,patch,fun Φ G hats θ hθ z hI k hphase ζ hζ=>
      law Φ G hats θ hθ z hI k hphase ζ ⟨hζ.1,hζ.2.trans (min_le_right ..)⟩⟩

/-- Fixed leading constants, then the fixed reference and all remaining guard
heights, then a scale common to every cutoff and every admitted finite pair. -/
theorem proposition_5_1 :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → C.cstar=1/8 →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Cz>0,let B:=comparison C hκ hκmax cw Cw ent A
    B.admissible ∧ BootstrapPositiveDeadline.coefficient C.hStar cw ent≤B.Csched ∧
    ∀P:ℝ,∀Cevt≥(1:ℝ),∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      Proposition51.Step C B h r n H te P A M Z Cz Cevt tol := by
  obtain ⟨cw,hcw,Cw,hCw,ent,hent,supply⟩:=BootstrapScalarLeadingSupply.exists_leading
  exact ⟨cw,hcw,Cw,hCw,ent,hent,Proposition51.on_leading hcw hCw hent supply⟩

end EulerLean.Patch
