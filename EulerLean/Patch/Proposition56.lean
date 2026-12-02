import EulerLean.Patch.Proposition51
import EulerLean.Patch.BootstrapFullReceiverLedger
import EulerLean.Patch.BootstrapJointWeightedGuard

/-! Proposition 5.6 for the original receiver. The explicit ten-term error,
the five-term weighted norm, the unweighted impulse and the signed growth
all use one common pair of phase and graph histories on the closed interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapOutgoingPairReference BootstrapScatteringDirection BootstrapReceiverEquation SourceNormalizationJetsC1
open BootstrapGrowthComparisonChoice ReceiverMaterialSupremum CurrentWeightedDifferenceIntegral ReceiverRemainderLedger
open scoped Topology

namespace Proposition56

def Remainder {q L:ℝ} {N:ℕ} {hq:1<q} (r:Reference) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S θ c Cevt Cled Cz:ℝ) : Prop :=
  let ε:=epsilon q L n
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  let EU:=(errors ε (BootstrapReceiverComponentCaps.values B h n Φ G te S)).1
  let w:=weight (BootstrapChartMaterial.nativeRate h n te)
  let R:=BootstrapMeasuredSectionAmplitude.residual h r n te θ Φ
  let δ:=deltaAt q L c Cevt Cled 2 S n
  δ≤deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n ∧
    IntegrableOn (fun s=>w s*|R s|) (Icc 0 S) ∧
    (∀v∈Icc (0:ℝ) S,(∫s in 0..v,w s*|R s|)/ε≤Cz*ζ+δ*(1+EU)) ∧
    ∀ψ:ℝ,let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
    let e:=fun s=>(w s-Real.exp (-lambda*s))*f s
    IntegrableOn e (Icc 0 S) ∧ (∫s in 0..S,|e s|)≤δ

def WeightedAuxiliary {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S A:ℝ) : Prop :=
  let F:=BootstrapJointWeightedGuard.quantity B h n Φ G te
  let a:=rate h te n Φ
  let EU:=(errors (epsilon q L n) (BootstrapReceiverComponentCaps.values B h n Φ G te S)).1
  (weightedNorm a S F:ℝ)≤A*((epsilon q L n+(eta q L n)^2)*(1+EU)) ∧
    ∃s∈Icc (0:ℝ) S,(weightedNorm a S F:ℝ)=weight a s*F s ∧ ∀u∈Icc (0:ℝ) S,weight a u*F u≤weight a s*F s

def OnPaths {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (r:Reference) (n:ℕ) (H te A M Z c Cevt Cled Cz tol:ℝ) : Prop :=
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  ∃(Φ:Phases n) (G:Graphs n),∀S:ℝ,Proposition51.Chart C h n H te S →
    Proposition51.Tracks C B h n Φ G te S ∧
    BootstrapStrictAuxiliaryGuards.Bounds C B h A M Cevt (min tol (1/2)) n Φ G te S ∧ WeightedAuxiliary B h n Φ G te S A ∧
    ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → Remainder r B h n Φ G te S θ c Cevt Cled Cz ∧
      (ζ≤Z → BootstrapOriginalStepComparison.Prefix h r B B.cw B.Cw B.sEnt te S θ Φ G)

end Proposition56

theorem Proposition56.on_leading {cw Cw ent:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent)
    (supply:BootstrapScalarLeadingSupply.Holds cw Cw ent):
    ∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → C.cstar=1/8 →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Ct>0,∃Cz>0,let B:=comparison C hκ hκmax cw Cw ent A
    B.admissible ∧ BootstrapPositiveDeadline.coefficient C.hStar cw ent≤B.Csched ∧
    ∃c>0,c≤1 ∧ ∃Cled>0,∀Cevt≥(1:ℝ),
      Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
        Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
        BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        Proposition56.OnPaths C B h r n H te A M Z c Cevt Cled Cz tol ∧ Proposition51.Step C B h r n H te P A M Z Ct Cevt tol := by
  intro κ hκ hκmax q h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨A,hA,M,hM,Z,hZ,Ct,hCt,hB,hcap,step⟩:=Proposition51.on_leading hcw hCw hent supply hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  let B:=comparison C hκ hκmax cw Cw ent A
  obtain ⟨Cr,hCr,raw⟩:=BootstrapFullReceiverLedger.eventually_on_prefix hκ hκmax h3 C r hr hOut hu hδ ha hk
  obtain ⟨c,hc,hc1,Cled,hled,all⟩:=raw B hB hcs rfl rfl
  refine ⟨A,hA,M,hM,Z,hZ,Ct,hCt,2*Cr,by positivity,hB,hcap,c,hc,hc1,Cled,hled,?_⟩
  intro Cevt hEvt
  obtain ⟨hlimit,at_scale⟩:=all Cevt hEvt
  refine ⟨hlimit,?_⟩
  intro P tol htol
  filter_upwards [step P Cevt hEvt tol htol,at_scale] with L step residual
  intro N n hq h H te hg data hz gap hn hit
  have doneStep:=step hg data hz gap hn hit
  obtain ⟨Φ,G,hist⟩:=doneStep.1
  refine ⟨⟨Φ,G,?_⟩,doneStep⟩
  intro S chart
  obtain ⟨hats,bounds,scalar⟩:=hist S chart
  refine ⟨hats,bounds,BootstrapJointWeightedGuard.norm_le chart.1 (hats S ⟨chart.1,le_rfl⟩) bounds,?_⟩
  intro θ hθ
  obtain ⟨hle,hI,price,model⟩:=residual hg hz hn gap hit chart.1 chart.2.1 chart.2.2 hats θ hθ
  refine ⟨⟨hle,hI,?_,model⟩,fun near=>scalar near θ hθ⟩
  intro v hv
  apply (price v hv).trans
  have hz':=BootstrapMeasuredOutgoingSection.discrepancy_le (centered h 1 (n+1) te) (referenceState r (turn h (n+1) te))
  have hprice:Cr*error h r (n+1) te (turn h (n+1) te)≤2*Cr*‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖:=
    (mul_le_mul_of_nonneg_left hz' hCr.le).trans_eq (by ring)
  exact add_le_add hprice le_rfl

theorem proposition_5_6 :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4),
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → C.cstar=1/8 →
    1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃A≥(1:ℝ),∃M≥(1:ℝ),∃Z>0,∃Ct>0,∃Cz>0,let B:=comparison C hκ hκmax cw Cw ent A
    B.admissible ∧ BootstrapPositiveDeadline.coefficient C.hStar cw ent≤B.Csched ∧
    ∃c>0,c≤1 ∧ ∃Cled>0,∀Cevt≥(1:ℝ),
      Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ},
        Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
        BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        Proposition56.OnPaths C B h r n H te A M Z c Cevt Cled Cz tol ∧ Proposition51.Step C B h r n H te P A M Z Ct Cevt tol := by
  obtain ⟨cw,hcw,Cw,hCw,ent,hent,supply⟩:=BootstrapScalarLeadingSupply.exists_leading
  exact ⟨cw,hcw,Cw,hCw,ent,hent,Proposition56.on_leading hcw hCw hent supply⟩

end EulerLean.Patch
