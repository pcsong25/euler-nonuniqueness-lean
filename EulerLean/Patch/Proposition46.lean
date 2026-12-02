import EulerLean.Patch.BootstrapSeparateStageDeadlines
import EulerLean.Patch.BootstrapGeometryAtContact
import EulerLean.Patch.BootstrapGeometryRightNeighborhood

/-! Proposition 4.6, joint continuation of geometry and growth. The
leading weights, isolated orbit and three concentration caps precede
the physical scale. The same scale works for every finite cutoff and
every preparation. The active signed step uses the measured direction
of its own donor, as in Proposition 5.1. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter Euler Vortex Scales BootstrapRegimeGeometry BootstrapFinitePair Definition41 BootstrapSectionTimes
open BootstrapClosedStopAlternatives BootstrapJointContact BootstrapContinuationEstimates BootstrapContinuationOnScale
open ReceiverRemainderLedger BootstrapChartAllowanceUniform BootstrapArcParametersAll
open scoped Topology

namespace Proposition46

def AtScale (q L:ℝ) (C:Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference)
    (d:Costs) (Cfr Cevt tol:ℝ):Prop:=
  BootstrapInitialRegime.Realized q L C B r ∧ ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},
    Prepared h C.BRef (r.orbit r.Ta) ψ →
      BootstrapFiniteInitialAction.Bounds C h ∧ Result C B r d h Cfr Cevt tol ∧ BootstrapSeparateStageDeadlines.Both C B r h

/-- Every original shooting parameter gives an actual regular finite family
with the full joint conclusion for its very same pair and initial centers. -/
theorem realize {q L Cfr Cevt tol:ℝ} {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {d:Costs}
    (valid:AtScale q L C B r d Cfr Cevt tol) {hq:1<q} {N:ℕ} (p:QuietHierarchyEulerParameterFamily.Parameters q L C.BRef N)
    (ψ:ℝ):∃h:Pair q L N hq,
    (∀(j:Fin (N+1)) (i:Fin 4),h.initialCenters 0 j i=QuietHierarchyEulerParameterFamily.centers q L C.BRef p (j,i) ∧
      h.initialCenters 1 j i=TriggeredHierarchyInitialData.centers q L C.BRef p (r.orbit r.Ta) ψ (j,i)) ∧
    (∀mode,BoundedEulerCanonicalWindow.Regular (h.evolution mode)) ∧
    BootstrapFiniteInitialAction.Bounds C h ∧ Result C B r d h Cfr Cevt tol ∧ BootstrapSeparateStageDeadlines.Both C B r h:=by
  obtain ⟨h,centers,regular,_⟩:=valid.1 (hq₀:=hq) N p ψ
  exact ⟨h,centers,regular,valid.2 ⟨p,centers⟩⟩

end Proposition46

theorem proposition_4_6 :
    ∃cw>0,∃Cw>cw,∃ent>0,∀{q δloc hStar δstar ε₀ Cfr:ℝ},3≤q →
    0<δloc → δloc<1/64 → 0<hStar → 2*hStar≤1/16 → 0<δstar → δstar≤1/16 → 0<ε₀ → ε₀≤1/16 →
    max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr → ∀(_degrees:Finset ℕ) (Kfloor:ℝ),
    ∃(C:Constants) (r:Reference) (d:Costs),r.valid C ∧ Fixed C r d δloc hStar δstar ε₀ Kfloor ∧
    let B:=comparisonConstants C d cw Cw ent
    B.admissible ∧ ∀Cevt≥(1:ℝ),
      Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L d.decay Cevt d.ledger 2 (B.Csched*(1+ell q L n)) n) atTop (𝓝 0) ∧
      ∀accuracy>0,∀Lbase:ℝ,∃tol∈Ioc (0:ℝ) accuracy,∃L≥Lbase,Real.log 8≤L ∧
        Proposition46.AtScale q L C B r d Cfr Cevt tol:=by
  obtain ⟨cw,hcw,Cw,hCw,ent,hent,supply⟩:=BootstrapScalarLeadingSupply.exists_leading
  refine ⟨cw,hcw,Cw,hCw,ent,hent,?_⟩
  intro q δloc hStar δstar ε₀ Cfr h3 hloc hlocMax hstar hu hδ hδMax hε he hfr degrees Kfloor
  obtain ⟨C,r,d,hr,fixed,hB,scales⟩:=BootstrapContinuationEstimates.choose hcw hCw hent supply h3 hloc hlocMax hstar hu hδ hδMax hε he hfr degrees Kfloor
  let B:=comparisonConstants C d cw Cw ent
  have hU:2*C.hStar≤1/16:=fixed.exitHeight ▸ hu
  have hd:C.δstar≤1/16:=fixed.chart ▸ hδMax
  have hE:C.ε₀≤1/16:=fixed.accuracy ▸ he
  have hK:1≤C.Kout:=((by norm_num:(1:ℝ)≤1024).trans (le_max_left ..)).trans ((le_max_right ..).trans fixed.outer)
  obtain ⟨δ₁,hδ₁,close⟩:=BootstrapGeometryAtContact.eventually_close h3 hr B hB hU hd fixed.arcTube fixed.cone hK hE fixed.chartArc fixed.arcPair
  obtain ⟨δ₂,hδ₂,restart⟩:=BootstrapGeometryRightNeighborhood.eventually_on_prefix h3 hr B hB hU hd fixed.arcTube fixed.cone hK hE fixed.chartArc fixed.arcPair
  have applyAt:=BootstrapContinuationOnScale.eventually_apply hcw supply h3 hr fixed hu hδMax he hB
  obtain ⟨lo,atScale⟩:=eventually_atTop.1 (close.and (restart.and applyAt))
  refine ⟨C,r,d,hr,fixed,hB,?_⟩
  intro Cevt hEvt
  obtain ⟨limit,select⟩:=scales Cevt hEvt
  refine ⟨limit,?_⟩
  intro accuracy pos Lbase
  let tol:=min accuracy (min δ₁ δ₂)
  have ht:0<tol:=lt_min pos (lt_min hδ₁ hδ₂)
  obtain ⟨L,hL,hlog,initial,estimates⟩:=select tol ht (max Lbase lo)
  obtain ⟨closed,right,common⟩:=atScale L ((le_max_right ..).trans hL)
  refine ⟨tol,⟨ht,min_le_left ..⟩,L,(le_max_left ..).trans hL,hlog,initial,?_⟩
  intro N hq h ψ prep
  obtain ⟨action,rows⟩:=estimates prep
  have earlier (H:ℝ) (old:∀t∈Ico (0:ℝ) H,Regime C B r h t):
      ∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t (sourceCap C B Cfr) ∧ ArcOnRegime C r h t d.window tol ∧
        Proposition44.PairOutput C r h t d.pairRadius d.pairCap d.pairGrowth (d.pairTarget/2) ∧ Proposition45Parameters.conclusion (H:=t) C h:=by
    intro t ht
    have reg:=old t ht
    have e:=rows t reg
    exact ⟨reg,e.2.2.2.1,e.1,e.2.1,e.2.2.2.2.1⟩
  have all:Result C B r d h Cfr Cevt tol:=by
    apply common prep rows (fun H hH old=>closed hH ((min_le_right ..).trans (min_le_left ..)) fixed.flight.2.2 prep (earlier H old))
    intro H hH old reg U hU quiet
    obtain ⟨V,hV,Q,physical⟩:=right hH hU ((min_le_right ..).trans (min_le_right ..)) fixed.flight.2.2 prep reg (earlier H old) quiet
    exact ⟨V,hV,Q,physical V ⟨hV.1.le,le_rfl⟩⟩
  exact ⟨action,all,BootstrapSeparateStageDeadlines.both all fixed.flight.2.2⟩

end EulerLean.Patch
