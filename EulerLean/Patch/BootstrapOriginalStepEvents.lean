import EulerLean.Patch.BootstrapShootingStep

import EulerLean.Patch.BootstrapNativePairEntry

/-! The original step conclusions on pp. 39–40. All admissible lifts and
paths at the actual first event use the same two measured section times.
Physical patch concentration at departure keeps the full age from time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalStepEvents
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial SourceSectionRadius
open SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapAdjacentLine BootstrapReceiverEquation
open BootstrapRegimeComparison BootstrapMeasuredSectionClock ReceiverShootingPhaseInterval
open BootstrapCoarserGraphHistory (Parameters)

def Conclusion {q L:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq)
    (C:BootstrapRegimeGeometry.Constants) (r:Reference) (B:BootstrapRegimeComparison.Constants)
    (H te P ζ₀ Cz tol:ℝ) : Prop :=
  let τ:=tau q L n
  let deadline:=te+τ*(B.Csched*(1+ell q L n))
      ∃ts∈Ioo te deadline,∃tout∈Ioo ts (ts+τ*C.Tplus),
      positive q L N n H C.hStar C.Rout (tags h)=some ts ∧ outgoing q L N n H C.hStar C.Rout (tags h)=some tout ∧
      MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
      (∀t∈Ico te ts,MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar) ∧
      radius (centers h 1 n tout)=(d q L n)^2*C.Rout ∧
      (∃g≥((d q L n)^2/τ)*(r.gstar/4),HasDerivAt (fun t=>radius (centers h 1 n t)) g tout) ∧
      |(tout-ts)/τ-r.Ta|<tol ∧
      (∀u φ:ℝ, |u|≤P*ReferenceBox.width q L n →
        HierarchySourceCurrentWeightedDefectC1.axes q L n (tags h 1) 0=FullChartSmooth.inverseTuple ((1,u,0),(φ,0)) →
        ∃Θ:ℝ,Circle.exp Θ=turn h n tout ∧ |Θ-(φ-tout/τ+Lemma510.phaseShift C r)|<tol ∧
          ‖centered h 1 n tout-referenceState r (turn h n tout)‖<tol) ∧
      (∀i:Fin 4,let μ:=canonicalTags h 1 n i tout
        let η:=eta q L n
        let ρ:=d q L n
        let age:=tout/τ
        let M:=2*C.patchAllowance .pair
        CorrectedEnergyStatic.variance μ≤M*(ρ*η)^2 ∧
          CorrectedEnergyStatic.deficit η (CanonicalSpatialRescaling.density ρ 1 μ)≤M*η^2 ∧
          BootstrapPatchQuantity.moment24 μ≤M*(ρ^24*(η*(1+age))^8) ∧
          SourceEssentialSupport.essentialSupport μ⊆Metric.closedBall (CorrectedEnergyStatic.center μ)
            (M*(ρ*SupportScale.polynomialRadius η age))) ∧
      ∀(Φ:Phases n) (G:Graphs n),(∀v∈Icc (0:ℝ) ((ts-te)/τ),At C B h n Φ G te (time te τ v)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
      ∀ζ∈Icc ‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖ ζ₀,
        |tout/τ-predicted q L C r n te (SignedCoefficient.H ψ)|<2*Cz/(lambda*mStar)*ζ+tol

theorem before_deadline {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Cz>0,∃ζ₀>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
      BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt≤B.Csched →
      ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      let τ:=tau q L n
      let deadline:=te+τ*(B.Csched*(1+ell q L n))
      deadline+τ*C.Tplus≤H →
      Conclusion (n:=n) h C r B H te P ζ₀ Cz tol := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,Z,hZ,clock⟩:=BootstrapCommonSectionClock.eventually_on_paths hκ hκmax h3 C r hr hOut hu hδ ha hk
  obtain ⟨_,_,_,_,shoot⟩:=BootstrapShootingStep.before_deadline hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Cz,hCz,Z,hZ,?_⟩
  intro B hB hcs hw hΛ hcap P tol htol
  filter_upwards [shoot B hB hcs hw hΛ hcap P tol htol,clock B hB hcs hw hΛ P tol htol] with L shoot clock
  intro H te N n hq h hg initial hz gap hn donor htime
  obtain ⟨ts,hts,tout,hto,pos,out,hvalue,hfirst,hrad,hder,hflight,hangle,_⟩:=shoot hg initial hz gap hn donor htime
  obtain ⟨te',_,donor',ts',_,pos',law⟩:=clock hg hz initial hn gap out
  have he:te'=te:=Option.some.inj (donor'.symm.trans donor)
  have hs:ts'=ts:=Option.some.inj (pos'.symm.trans pos)
  subst te'
  subst ts'
  refine ⟨ts,hts,tout,hto,pos,out,hvalue,hfirst,hrad,hder,hflight,hangle,?_,?_⟩
  · intro i
    have ht:=BootstrapOutgoingPairGeometry.entry_mem hg hn.le out
    have hpair:inStage q L N n H C.hStar C.Rout (tags h) 1 .pair tout:=⟨rfl,tout,le_rfl,out⟩
    have hP:=(hg.2.2.choose_spec.2.1.2.2 1 n hn.le tout ht).2.2.1 .pair hpair i
    obtain ⟨hp,hpos,hmass,heq⟩:=BootstrapArcMaterial.probability_at hg 1 ht n i
    have hcar:=BootstrapChartMaterial.macro_carrier hg 1 ht hn.le i
    have hc:=SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable (isCompact_closedBall _ _) hcar
    have hm:=SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass
    have hP':=(BootstrapFiniteMaterial.quantity_congr heq (d_pos q L n) _ _).trans_le hP
    exact (BootstrapPatchQuantity.le_iff (d_pos q L n) (eta_pos q L n) (div_nonneg ht.1 (tau_pos q L n).le) hc hm).mp hP'
  · intro Φ G hats θ hθ
    dsimp only
    intro z hz k hphase ζ hζ
    exact (law Φ G hats θ hθ).2 z hz k hphase ζ hζ

end EulerLean.Patch.BootstrapOriginalStepEvents
