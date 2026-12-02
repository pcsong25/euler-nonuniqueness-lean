import EulerLean.Patch.BootstrapSectionLeftPersistence
import EulerLean.Patch.BootstrapPhysicalCoreMargin
import EulerLean.Patch.BootstrapNativePatchContinuity
import EulerLean.Patch.Proposition44

/-! Actual physical endpoint closure at a non-event contact. The inputs
are the already-proved analytic outputs on earlier regimes; no Regime,
open carrier or desired quantity bound is assumed at the contact. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAccidentalPatchBoundary
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapChartAllowanceUniform BootstrapStaticCompatibility BootstrapSectionLeftPersistence
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

/-- The literal chart, compact-arc and pair outputs imply the improved
patch allowance of EACH stage, including both stages at a seam. -/
theorem quantity_on_prefix {H Ccap Rpair CpRaw Cgrow E:ℝ}
    (hg:Regime C B r h H) (hc:Outputs C B h H Ccap) (ha:ArcOutput C r h H)
    (hp:Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E)
    (mode:Fin 2) {n:ℕ} (hn:n≤N) {t:ℝ} (ht:t∈Icc (0:ℝ) H)
    (st:Stage) (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st t) (i:Fin 4):
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)≤C.patchAllowance st:=by
  cases st with
  | chart =>exact ((hc.1 ht hn mode hs).1 t ⟨ht.1,le_rfl⟩).1 i
  | arc =>
    have hm:mode=1:=hs.1
    subst mode
    obtain ⟨_,_,_,_,hi,_,_⟩:=ha t ht n hs
    exact (hi i).1
  | pair =>
    obtain ⟨hm,tout,hto,hout⟩:=hs
    subst mode
    obtain ⟨turn,hm,_,_⟩:=hg.2.2
    exact ((hp n hn tout hout turn hm).1 t ⟨hto,ht.2⟩).1 i |>.1

/-- The improved physical quantity passes to the contact at its SAME
stage allowance. The provisional factor two therefore has a strict gap. -/
theorem quantity_at_boundary {S Ccap Rpair CpRaw Cgrow E:ℝ}
    (h3:3≤q) (hC:C.positive) (hS:S∈Ioc (0:ℝ) 1)
    (hNo:∀n≤N,positive q L N n S C.hStar C.Rout (tags h)≠some S ∧
      outgoing q L N n S C.hStar C.Rout (tags h)≠some S)
    (before:∀H∈Ico (0:ℝ) S,Regime C B r h H ∧ Outputs C B h H Ccap ∧
      ArcOutput C r h H ∧ Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E)
    (mode:Fin 2) {n:ℕ} (hn:n≤N) (st:Stage)
    (hs:inStage q L N n S C.hStar C.Rout (tags h) mode st S) (i:Fin 4):
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h mode n i S)≤C.patchAllowance st ∧
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h mode n i S)<2*C.patchAllowance st:=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  have hSub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have hc:=((BootstrapNativePatchContinuity.quantity_continuous h h3 mode n i)
    S ⟨hS.1.le,hS.2⟩).mono hSub
  have hStage:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,∀n≤N,∀(mode:Fin 2)(st:Stage),
      inStage q L N n S C.hStar C.Rout (tags h) mode st S→
        inStage q L N n t C.hStar C.Rout (tags h) mode st t:=
    (stage_at_left h h3 ⟨hS.1.le,hS.2⟩ hNo).filter_mono
      (nhdsWithin_mono _ Ico_subset_Icc_self)
  have hSelf:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,t∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  have hb:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
        (tags h mode n i t)≤C.patchAllowance st:=by
    filter_upwards [hSelf,hStage] with t ht hStage
    obtain ⟨hg,hc,ha,hp⟩:=before t ht
    exact quantity_on_prefix hg hc ha hp mode hn ⟨ht.1,le_rfl⟩ st (hStage n hn mode st hs) i
  have hLe:=le_of_tendsto hc hb
  have hcap:0<C.patchAllowance st:=by
    obtain ⟨_,_,_,_,_,_,_,_,hrot,harc,hpair,_,_,_,_,_,_,_,_⟩:=hC
    cases st with
    | chart =>exact hrot
    | arc =>exact harc
    | pair =>exact hpair
  exact ⟨hLe,hLe.trans_lt (by linarith only [hcap])⟩

/-- The derived half-macro confinement passes to an OPEN full macro
ball. This holds at every positive boundary, whether or not it is an event. -/
theorem macro_at_boundary {S:ℝ} (h3:3≤q) (hC:C.positive) (hS:S∈Ioc (0:ℝ) 1)
    (before:∀H∈Ico (0:ℝ) S,Proposition45Parameters.conclusion (H:=H) C h)
    (mode:Fin 2) {n:ℕ} (hn:n≤N) (i:Fin 4):
    SourceEssentialSupport.essentialSupport (tags h mode n i S)⊆
      Metric.ball (reference h mode S+(R L n:Plane)) (C.δloc*R L n):=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  have hSub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have hc:=((BootstrapMaterialRadius.macro_continuous h h3 mode n i) S ⟨hS.1.le,hS.2⟩).mono hSub
  have hSelf:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,t∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  have hb:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,
      BootstrapMaterialRadius.radius h mode n i (fun u=>reference h mode u+(R L n:Plane)) t≤C.δloc*R L n/2:=by
    filter_upwards [hSelf] with t ht
    have hs:SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
        Metric.ball (reference h mode t+(R L n:Plane)) (C.δloc*R L n/2):=fun x hx=>
      ((before t ht t ⟨ht.1,le_rfl⟩).2 mode).2 n hn (mem_iUnion_of_mem i hx)
    exact ((BootstrapMaterialRadius.support_ball_iff h h3 mode n i _ (hSub ht)).mp hs).le
  apply (BootstrapMaterialRadius.support_ball_iff h h3 mode n i _ ⟨hS.1.le,hS.2⟩).mpr
  exact (le_of_tendsto hc hb).trans_lt (half_lt_self (mul_pos hC.1 (R_pos L n)))

/-- The improved analytic packets on every earlier regime yield the
true physical patch guards AT a non-event boundary, with a single core
smallness threshold before every cutoff. No regime is assumed there. -/
theorem eventually_physical_at_boundary {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants} {r:Reference} {S Ccap Rpair CpRaw Cgrow E:ℝ},
      S∈Ioc (0:ℝ) 1→
      (∀n≤N,positive q L N n S C.hStar C.Rout (tags h)≠some S ∧
        outgoing q L N n S C.hStar C.Rout (tags h)≠some S)→
      (∀H∈Ico (0:ℝ) S,Regime C B r h H ∧ Outputs C B h H Ccap ∧ ArcOutput C r h H ∧
        Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E ∧ Proposition45Parameters.conclusion (H:=H) C h)→
      ∃turn,Matched C r h S turn ∧ ∀(mode:Fin 2)(n:ℕ),n≤N→
        (∀st:Stage,inStage q L N n S C.hStar C.Rout (tags h) mode st S→∀i:Fin 4,
          BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
            (tags h mode n i S)<2*C.patchAllowance st) ∧
        (∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode n i S)⊆
          Metric.ball (reference h mode S+(R L n:Plane)) (C.δloc*R L n)) ∧
        (∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode n i S)⊆
          Metric.ball (center (tags h mode n i S)) ((C.cstar/32)*d q L n)) ∧
        ∀tout:ℝ,outgoing q L N n S C.hStar C.Rout (tags h)=some tout→∀i:Fin 4,
          SourceEssentialSupport.essentialSupport (tags h mode n i S)⊆
            Metric.ball (center (tags h mode n i S)) (pairRadius h n tout*d q L n):=by
  let A:=max C.Crot (max C.Carc C.Cpair)
  let ξ:=min (C.cstar/64) (C.ε₀/16)
  have hpos:=hC
  obtain ⟨_,_,_,_,hcs,_,_,_,hrot,_,_,_,_,_,_,_,_,_,heps⟩:=hpos
  have hA:0≤A:=(hrot.trans_le (le_max_left ..)).le
  have hξ:0<ξ:=lt_min (div_pos hcs (by norm_num)) (div_pos heps (by norm_num))
  filter_upwards [BootstrapPhysicalCoreMargin.eventually_all h3 hA hξ] with L core
  intro N hq h B r S Ccap Rpair CpRaw Cgrow E hS hNo before
  have packets:∀H∈Ico (0:ℝ) S,Regime C B r h H ∧ Outputs C B h H Ccap ∧ ArcOutput C r h H ∧
      Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E:=fun H ht=>
    ⟨(before H ht).1,(before H ht).2.1,(before H ht).2.2.1,(before H ht).2.2.2.1⟩
  obtain ⟨turn,hm⟩:=matched_at_boundary h3 hS hNo (fun H ht=>
    ⟨(before H ht).1.2.2.choose,(before H ht).1.2.2.choose_spec.1⟩)
  have qbound (mode:Fin 2) (n:ℕ) (hn:n≤N) (i:Fin 4):
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
        (tags h mode n i S)≤A:=by
    obtain ⟨st,hst⟩:=covers (q:=q) (L:=L) (H:=S) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode hS.1.le
    have hq:=(quantity_at_boundary h3 hC hS hNo packets mode hn st hst i).1
    apply hq.trans
    cases st with
    | chart =>exact le_max_left ..
    | arc =>exact (le_max_left _ _).trans (le_max_right _ _)
    | pair =>exact (le_max_right _ _).trans (le_max_right _ _)
  have hc (mode:Fin 2) (n:ℕ) (hn:n≤N) (i:Fin 4):
      SourceEssentialSupport.essentialSupport (tags h mode n i S)⊆
        Metric.ball (center (tags h mode n i S)) (ξ*d q L n):=
    core h mode n i S ⟨hS.1.le,hS.2⟩ (qbound mode n hn i)
  refine ⟨turn,hm,?_⟩
  intro mode n hn
  refine ⟨fun st hs i=>(quantity_at_boundary h3 hC hS hNo packets mode hn st hs i).2,
    fun i=>macro_at_boundary h3 hC hS (fun H ht=>(before H ht).2.2.2.2) mode hn i,?_,?_⟩
  · intro i
    exact (hc mode n hn i).trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (by linarith only [hcs]:C.cstar/64≤C.cstar/32)) (d_pos q L n).le))
  · intro tout hout i
    have hr: C.ε₀/8<pairRadius h n tout:=by
      have hlen:=hm.2.2 n hn tout hout
      change C.ε₀<min ‖GeneralPairs.d₁ (centers h 1 n tout)‖ ‖GeneralPairs.d₂ (centers h 1 n tout)‖/(8*d q L n) at hlen
      change C.ε₀/8<min ‖GeneralPairs.d₁ (centers h 1 n tout)‖ ‖GeneralPairs.d₂ (centers h 1 n tout)‖/(64*d q L n)
      apply (lt_div_iff₀ (by positivity [d_pos q L n])).mpr
      have hh:=(lt_div_iff₀ (by positivity [d_pos q L n])).mp hlen
      nlinarith only [hh]
    have hx:ξ≤pairRadius h n tout:=(min_le_right _ _).trans
      ((by linarith only [heps]:C.ε₀/16≤C.ε₀/8).trans hr.le)
    exact (hc mode n hn i).trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hx (d_pos q L n).le))

end EulerLean.Patch.BootstrapAccidentalPatchBoundary
