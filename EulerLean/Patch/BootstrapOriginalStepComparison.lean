import EulerLean.Patch.BootstrapScalarLeadingSupply
import EulerLean.Patch.BootstrapOriginalStepEvents
import EulerLean.Patch.Proposition55

/-! The physical scalar equation, signed growth and both deadlines in
Proposition 5.1, with one measured donor and one family of retained paths.
The leading weights and entrance time are chosen before the geometric orbit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalStepComparison
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapChartMaterial BootstrapRegimeComparison BootstrapReceiverEquation BootstrapScatteringDirection
open BootstrapReceiverNativeSystem CurrentWeightedDifferenceIntegral BootstrapOutgoingPairReference
open SourceNormalizationJetsC1 ReceiverShootingPhaseInterval ReceiverMaterialSupremum

def Prefix {q L:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference)
    (B:BootstrapRegimeComparison.Constants) (cw Cw ent te S θ:ℝ) (Φ:Phases n) (G:Graphs n) : Prop :=
  let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
  let line:=BootstrapAdjacentLine.mean h 1 n te-BootstrapAdjacentLine.mean h 1 (n+1) te
  let w:=weight (nativeRate h n te)
  let Δ:=physical h n te
  let ε:=epsilon q L n
  let EU:=(errors ε (components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ))).1
  (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
    MaterialReceiverSectionPhase.relative (canonicalTags h 1) n te θ (Φ (Fin.last n) 0)=
      θ+Φ (Fin.last n) 0 te+Real.pi/4-2*Complex.arg line ∧
    Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ ∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤nativeRate h n te s) ∧ EU≤Cw-1 ∧
    (∀s∈Icc (0:ℝ) S,|w s*Δ s|<Cw*ε) ∧
    ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
      ∀s∈Icc ent S,cw*ε<w s*Δ s

def ReachesPositive {q L:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq)
    (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants) (H te:ℝ) : Prop :=
  let deadline:=te+tau q L n*(B.Csched*(1+ell q L n))
  deadline≤H → ∃ts∈Ico te deadline,
    positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
    ∀s∈Ico te ts,MaterialCombinedGeometricStop.physicalDifference q L n (tags h) s≠C.hStar

theorem on_leading {cw Cw ent:ℝ} (hent:0<ent) (grow:BootstrapScalarLeadingSupply.Holds cw Cw ent):
    ∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃Cz>0,∃Z>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
    BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt≤B.Csched →
    ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      (∀{S:ℝ} (Φ:Phases n) (G:Graphs n),0≤S → let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
        ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z →
        ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → Prefix h r B cw Cw ent te S θ Φ G) ∧
      ReachesPositive (n:=n) h C B H te ∧
      (te+tau q L n*(B.Csched*(1+ell q L n))+tau q L n*C.Tplus≤H →
        BootstrapOriginalStepEvents.Conclusion (n:=n) h C r B H te P Z Cz tol) := by
  intro κ hκ hκmax
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Z₁,hZ₁,scalar⟩:=grow hκ hκmax h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,Z₂,hZ₂,shoot⟩:=BootstrapOriginalStepEvents.before_deadline hκ hκmax h3 C r hr hOut hu hδ ha hk
  let Z:=min Z₁ Z₂
  refine ⟨Cz,hCz,Z,lt_min hZ₁ hZ₂,?_⟩
  intro B hB hcs hw hΛ hcap P tol htol
  obtain ⟨Mc,_,Mr,_,Cc,_,laws⟩:=Proposition55.on_paths_ordered hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  have hRef:0≤C.BRef:=hr.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  filter_upwards [scalar B hB hcs hw hΛ,shoot B hB hcs hw hΛ hcap P tol htol,laws B hB hw hΛ,
    BootstrapPositiveDeadline.forced_section h3 C B hu hδ hRef hcap] with L scalar shoot laws force
  intro N n hq h H te hg init hz gap hn hit
  refine ⟨?_,force hg hn hit,?_⟩
  · intro S Φ G hS hend hchart hats hnear θ hθ
    obtain ⟨hEU,upper,lower⟩:=scalar hg hz init.1 hn gap hit hS hend hchart hats (hnear.trans (min_le_left ..)) θ hθ
    have rows:=laws hg hz hn hit hS hend hchart hats
    obtain ⟨hdir,hphase,heq,hweight⟩:=rows.1 θ hθ
    have ids:=BootstrapStoredGrowth.identify hg (BootstrapOutgoingPairGeometry.entry_mem hg hn hit).1 hend hchart Φ
    refine ⟨hdir,hphase,heq,hweight,fun s hs=>(rows.2.2.1 s hs).1,hEU,?_,?_⟩
    · intro s hs
      obtain ⟨_,hw,hd⟩:=ids s hs
      simpa only [hw,hd] using upper s hs
    · intro z hI k hphase' s hs
      obtain ⟨_,hw,hd⟩:=ids s ⟨hent.le.trans hs.1,hs.2⟩
      simpa only [hw,hd] using lower z hI k hphase' s hs
  · intro htime
    obtain ⟨ts,hts,tout,hto,hpos,hout,hV,hfirst,hR,hjet,hf,hθ,hpatch,htime⟩:=shoot hg init hz gap hn hit htime
    refine ⟨ts,hts,tout,hto,hpos,hout,hV,hfirst,hR,hjet,hf,hθ,hpatch,?_⟩
    intro Φ G hats θ hθ
    dsimp only
    intro z hz k hphase ζ hζ
    exact htime Φ G hats θ hθ z hz k hphase ζ ⟨hζ.1,hζ.2.trans (min_le_right ..)⟩

theorem exists_leading :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃Cz>0,∃Z>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
    BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt≤B.Csched →
    ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      (∀{S:ℝ} (Φ:Phases n) (G:Graphs n),0≤S → let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
        ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖≤Z →
        ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → Prefix h r B cw Cw ent te S θ Φ G) ∧
      ReachesPositive (n:=n) h C B H te ∧
      (te+tau q L n*(B.Csched*(1+ell q L n))+tau q L n*C.Tplus≤H →
        BootstrapOriginalStepEvents.Conclusion (n:=n) h C r B H te P Z Cz tol) := by
  obtain ⟨cw,hcw,Cw,hCw,ent,hent,supply⟩:=BootstrapScalarLeadingSupply.exists_leading
  exact ⟨cw,hcw,Cw,hCw,ent,hent,on_leading hent supply⟩

end EulerLean.Patch.BootstrapOriginalStepComparison
