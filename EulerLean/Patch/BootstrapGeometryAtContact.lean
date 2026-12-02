import EulerLean.Patch.BootstrapChartAtAnyContact
import EulerLean.Patch.BootstrapOldPairContact
import EulerLean.Patch.BootstrapAllContactPatch
import EulerLean.Patch.BootstrapFirstContactDirections
import EulerLean.Patch.BootstrapClosedChartContact
import EulerLean.Patch.BootstrapArcAtAnyContact

/-! Actual geometry at a first contact from strictly earlier original
regimes. Every prescribed new section is included; no contact regime or
closedness of an open carrier is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGeometryAtContact
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapSectionTimes
open BootstrapRegimeGeometry Definition41 BootstrapChartAllowanceUniform BootstrapStaticCompatibility BootstrapArcParametersAll
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

private theorem bounds_of_improvement {n:ℕ} {tout t:ℝ} {e:Circle} (hC:C.positive) (ht:tout≤t)
    (hi:BootstrapNativePairStrict.Improvement C h n tout t e)
    (hoff:‖offset q L n (tags h 1) t‖≤2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q)):
    PairBounds C h e n tout t:=by
  let len:=C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
  let y:=GeneralPairs.q (centers h 1 n t)
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc,hC0,heps⟩:=hC
  have hlen:0<len:=add_pos_of_pos_of_nonneg (mul_pos hK (d_pos q L n))
    (mul_nonneg (div_pos (Gamma_pos q L n) (d_pos q L n)).le (sub_nonneg.mpr ht))
  obtain ⟨_,⟨lower,upper,transverse⟩,dipoles⟩:=hi
  have pr : 0 < inner ℝ y (e:Plane):=(mul_pos (mul_pos (by norm_num) hc) hlen).trans lower
  refine ⟨(by nlinarith only [lower,mul_pos hc hlen]),
    upper.le.trans (mul_le_mul_of_nonneg_right (half_le_self hC0.le) hlen.le),
    transverse.le.trans (mul_le_mul_of_nonneg_right (half_le_self heps.le) pr.le),?_,?_,hoff⟩
  · have hb:=dipoles (0:Fin 2)
    simp only [SourceCanonicalCompanionSharp.tag,if_true,show (1:Fin 2)≠0 by decide,if_false] at hb
    exact hb.le.trans (mul_le_mul_of_nonneg_right (half_le_self heps.le) (d_pos q L n).le)
  · have hb:=dipoles (1:Fin 2)
    simp only [SourceCanonicalCompanionSharp.tag,show (1:Fin 2)≠0 by decide,if_false,if_true] at hb
    exact hb.le.trans (mul_le_mul_of_nonneg_right (half_le_self heps.le) (d_pos q L n).le)

/-- Any supplied matched function may be used for all pair directions
of an earlier real regime. The actual PairOutput proves the replacement;
no equality of independently chosen existential rotations is asserted. -/
private theorem reframe {H Rpair CpRaw Cgrow E:ℝ} (reg:Regime C B r h H)
    (pairs:Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E)
    (turn:ℕ→Circle) (hm:Matched C r h H turn):
    Geometry C h H r.orbit (fun n=>turn n*r.baseDirection):=by
  have old:=reg.2.2.choose_spec.2.1
  refine ⟨old.1,old.2.1,?_⟩
  intro mode n hn t ht
  obtain ⟨age,hmacro,qty,core,chart,arc,pair⟩:=old.2.2 mode n hn t ht
  refine ⟨age,hmacro,qty,core,chart,arc,?_⟩
  intro hs tout hout
  have inTime:tout≤t:=by
    obtain ⟨_,u,hu,hit⟩:=hs
    exact (Option.some.inj (hout.symm.trans hit)).symm ▸ hu
  have mode1:mode=1:=hs.1
  subst mode
  have previous:=pair hs tout hout
  have improved:=(pairs n hn tout hout turn hm).1 t ⟨inTime,ht.2⟩
  exact ⟨bounds_of_improvement old.2.1 inTime improved previous.1.2.2.2.2.2,previous.2⟩

private theorem quiet_at_end {H:ℝ} (h3:3≤q) (hH:H∈Ioc (0:ℝ) 1)
    (before:∀t∈Ico (0:ℝ) H,Regime C B r h t) (n:ℕ) (hn:n≤N):
    |unstable q L n (tags h 0) H|≤C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
  have cl:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.1.ne];exact ⟨hH.1.le,le_rfl⟩
  have sub:Ico (0:ℝ) H⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hH.2⟩
  have hc:ContinuousOn (fun t=>|unstable q L n (tags h 0) t|) (Icc (0:ℝ) 1):=
    (ContinuousUnstableObservable.continuous_value.comp_continuousOn (BootstrapFiniteSections.axes_continuous h h3 0 n).fst).abs
  apply ContinuousWithinAt.closure_le cl ((hc H ⟨hH.1.le,hH.2⟩).mono sub) continuousWithinAt_const
  intro t ht
  have geo:=(before t ht).2.2.choose_spec.2.1
  exact ((geo.2.2 0 n hn t ⟨ht.1,le_rfl⟩).2.2.2.2.1 (Or.inl rfl)).2.2.2.2.1 rfl

/-- Actual closed geometry from the improved statements on strictly
shorter physical prefixes. New sections and the endpoint one are included;
the quiet row stays weak, as required by the closed shooting box. -/
theorem eventually_with_directions {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout)
    (he:C.ε₀≤1/16) (hArcCap:C.Crot≤C.Carc) (hPairCap:C.Carc≤C.Cpair):
    ∃δ>0,∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H Ccap Rpair CpRaw Cgrow E ψ w ε:ℝ},H∈Ioc (0:ℝ) 1 → ε≤δ → r.Ta+w<C.Tplus →
      Prepared h C.BRef (r.orbit r.Ta) ψ →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε ∧
        Proposition44.PairOutput C r h t Rpair CpRaw Cgrow E ∧ Proposition45Parameters.conclusion (H:=t) C h) →
      ∃turn:ℕ→Circle,Matched C r h H turn ∧ Geometry C h H r.orbit (fun n=>turn n*r.baseDirection) ∧
        (∀t∈Ico (0:ℝ) H,Matched C r h t turn) ∧
        ∀n≤N,outgoing q L N n H C.hStar C.Rout (tags h)=some H →
          ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,H≤t → PairBounds C h (turn n*r.baseDirection) n H t:=by
  obtain ⟨δ,hδ,directions⟩:=BootstrapFirstContactDirections.eventually_matched h3 hr B hB hu hd ha hk hK he
  let A:=max C.Crot (max C.Carc C.Cpair)
  let ξ:=min (C.cstar/64) (C.ε₀/16)
  have hpos:=hr.1
  obtain ⟨_,_,_,_,hcs,_,_,_,hrot,_,_,_,_,_,hCW,_,_,_,heps⟩:=hpos
  have hA:0≤A:=(hrot.trans_le (le_max_left ..)).le
  have hξ:0<ξ:=lt_min (div_pos hcs (by norm_num)) (div_pos heps (by norm_num))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [directions,BootstrapPhysicalCoreMargin.eventually_all h3 hA hξ,
    BootstrapClosedChartContact.eventually_at_end h3 hr B hB hu hd ha hk,
    BootstrapArcAtAnyContact.eventually_near h3 hr B hB hu hd ha hk,eventually_ge_atTop (0:ℝ)]
    with L dirs core closedChart arcs hL
  intro N hq h H Ccap Rpair CpRaw Cgrow E ψ w ε hH accuracy finish hp before
  have zero:=BootstrapDonorImpulse.initiallyZero_of_prepared (before 0 ⟨le_rfl,hH.1⟩).1 hp
  have old:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε:=
    fun t ht=>⟨(before t ht).1,(before t ht).2.1,(before t ht).2.2.1⟩
  obtain ⟨different,turn,hm,past,newPairs⟩:=dirs hH accuracy finish zero old
  have distinct (n:ℕ) (hn:n<N):¬(positive q L N n H C.hStar C.Rout (tags h)=some H ∧
      outgoing q L N n H C.hStar C.Rout (tags h)=some H):=fun hs=>different n hn hs.1 hs.2
  have packets:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOutput C r h t ∧
      Proposition44.PairOutput C r h t Rpair CpRaw Cgrow E:=fun t ht=>
    ⟨(before t ht).1,(before t ht).2.1,(before t ht).2.2.1.1,(before t ht).2.2.2.1⟩
  have quantity (mode:Fin 2) (n:ℕ) (hn:n≤N) (st:Stage)
      (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st H) (i:Fin 4):
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (H/tau q L n) (tags h mode n i H)≤C.patchAllowance st:=
    BootstrapAllContactPatch.quantity_at_contact h3 hr.1 hArcCap hPairCap hH distinct packets mode hn st hs i
  have qbound (mode:Fin 2) (n:ℕ) (hn:n≤N) (i:Fin 4):
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (H/tau q L n) (tags h mode n i H)≤A:=by
    obtain ⟨st,hst⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode hH.1.le
    apply (quantity mode n hn st hst i).trans
    cases st with
    | chart =>exact le_max_left ..
    | arc =>exact (le_max_left _ _).trans (le_max_right _ _)
    | pair =>exact (le_max_right _ _).trans (le_max_right _ _)
  have hc (mode:Fin 2) (n:ℕ) (hn:n≤N) (i:Fin 4):
      SourceEssentialSupport.essentialSupport (tags h mode n i H)⊆
        Metric.ball (center (tags h mode n i H)) (ξ*d q L n):=
    core h mode n i H ⟨hH.1.le,hH.2⟩ (qbound mode n hn i)
  refine ⟨turn,hm,?_,past,newPairs⟩
  refine ⟨⟨hH.1.le,hH.2⟩,hr.1,?_⟩
  intro mode n hn t ht
  rcases ht.2.lt_or_eq with earlier|eq
  · have geo:=reframe (before t ⟨ht.1,earlier⟩).1 (before t ⟨ht.1,earlier⟩).2.2.2.1 turn (past t ⟨ht.1,earlier⟩)
    have previous:=geo.2.2 mode n hn t ⟨ht.1,le_rfl⟩
    have stage (st:Stage):inStage q L N n H C.hStar C.Rout (tags h) mode st t ↔
        inStage q L N n t C.hStar C.Rout (tags h) mode st t:=
      (BootstrapSectionRestriction.inStage_prefix h h3 ht.1 ⟨hH.1.le,hH.2⟩ earlier.le mode st le_rfl).symm
    refine ⟨previous.1,previous.2.1,?_,?_,?_,?_,?_⟩
    · exact fun st hs=>previous.2.2.1 st ((stage st).mp hs)
    · exact fun hs=>previous.2.2.2.1 (hs.imp ((stage .chart).mp) ((stage .arc).mp))
    · exact fun hs=>previous.2.2.2.2.1 ((stage .chart).mp hs)
    · intro hs ts hit
      have hitT:positive q L N n t C.hStar C.Rout (tags h)=some ts:=by
        obtain ⟨_,_,⟨u,hu,heq⟩,_⟩:=hs
        exact (BootstrapSectionRestriction.positive_prefix h h3 ht.1 ⟨hH.1.le,hH.2⟩ earlier.le).trans
          (BootstrapSectionRestriction.clip_some.mpr ⟨hit,(Option.some.inj (hit.symm.trans heq)).symm ▸ hu⟩)
      exact previous.2.2.2.2.2.1 ((stage .arc).mp hs) ts hitT
    · intro hs tout hit
      have hitT:outgoing q L N n t C.hStar C.Rout (tags h)=some tout:=by
        obtain ⟨_,u,hu,heq⟩:=hs
        exact (BootstrapSectionRestriction.outgoing_prefix h h3 ht.1 ⟨hH.1.le,hH.2⟩ earlier.le).trans
          (BootstrapSectionRestriction.clip_some.mpr ⟨hit,(Option.some.inj (hit.symm.trans heq)).symm ▸ hu⟩)
      exact previous.2.2.2.2.2.2 ((stage .pair).mp hs) tout hitT
  · subst t
    refine ⟨((div_le_div_iff_of_pos_right (tau_pos q L n)).mpr hH.2).trans (inv_tau_le_eta_neg_half h3 hL n),
      fun i=>BootstrapAccidentalPatchBoundary.macro_at_boundary h3 hr.1 hH
        (fun t ht=>(before t ht).2.2.2.2) mode hn i,?_,?_,?_,?_,?_⟩
    · intro st hs i
      have cap:0<C.patchAllowance st:=by
        obtain ⟨_,_,_,_,_,_,_,_,hr,ha,hp,_⟩:=hr.1
        cases st with | chart=>exact hr | arc=>exact ha | pair=>exact hp
      exact (quantity mode n hn st hs i).trans (by linarith only [cap])
    · intro _ i
      exact (hc mode n hn i).trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (by linarith only [hcs]:C.cstar/64≤C.cstar/32)) (d_pos q L n).le))
    · intro hs
      obtain ⟨inchart,integrable,integral⟩:=closedChart hH hp (fun t ht=>⟨(before t ht).1,(before t ht).2.1⟩) mode hn hs
      have rows:=(BootstrapChartAtAnyContact.from_prefixes h3 hr.1 hH (fun t ht=>(before t ht).2.1) mode hn hs).2.2.2
      have atH:=mem_of_mem_nhdsWithin (show H∈Icc (0:ℝ) 1 from ⟨hH.1.le,hH.2⟩) rows
      refine ⟨inchart,atH.1.le,atH.2.1.le,(by simpa only [mul_assoc] using atH.2.2.le),?_,integrable,integral.trans (by linarith only [hCW])⟩
      intro eq
      subst mode
      exact quiet_at_end h3 hH (fun t ht=>(before t ht).1) n hn
    · intro hs ts hit
      have mode1:mode=1:=hs.1
      subst mode
      exact (mem_of_mem_nhdsWithin (show H∈Icc (0:ℝ) 1 from ⟨hH.1.le,hH.2⟩) (arcs hH finish zero hit hs old)) le_rfl
    · intro hs tout hit
      have mode1:mode=1:=hs.1
      subst mode
      obtain ⟨_,u,hu,heq⟩:=hs
      have hto:tout≤H:=(Option.some.inj (hit.symm.trans heq)).symm ▸ hu
      refine ⟨?_,?_⟩
      · rcases hto.lt_or_eq with earlier|eq
        · have rows:=BootstrapOldPairContact.from_prefixes h3 hr.1 hH hn earlier hit turn hm
            (fun t ht=>⟨(before t ht).1,(before t ht).2.2.2.1,(before t ht).2.2.2.2⟩)
          have row:=mem_of_mem_nhdsWithin (show H∈Icc (0:ℝ) 1 from ⟨hH.1.le,hH.2⟩) rows
          exact ⟨row.1.le,row.2.1.le,row.2.2.1.le,row.2.2.2.1.le,row.2.2.2.2.1.le,row.2.2.2.2.2.le⟩
        · subst tout
          exact (mem_of_mem_nhdsWithin (show H∈Icc (0:ℝ) 1 from ⟨hH.1.le,hH.2⟩) (newPairs n hn hit)) le_rfl
      · intro i
        have radius: C.ε₀/8<pairRadius h n tout:=by
          have hlen:=hm.2.2 n hn tout hit
          change C.ε₀<min ‖GeneralPairs.d₁ (centers h 1 n tout)‖ ‖GeneralPairs.d₂ (centers h 1 n tout)‖/(8*d q L n) at hlen
          change C.ε₀/8<min ‖GeneralPairs.d₁ (centers h 1 n tout)‖ ‖GeneralPairs.d₂ (centers h 1 n tout)‖/(64*d q L n)
          apply (lt_div_iff₀ (by positivity [d_pos q L n])).mpr
          have hh:=(lt_div_iff₀ (by positivity [d_pos q L n])).mp hlen
          nlinarith only [hh]
        have hx:ξ≤pairRadius h n tout:=(min_le_right _ _).trans
          ((by linarith only [heps]:C.ε₀/16≤C.ε₀/8).trans radius.le)
        exact (hc 1 n hn i).trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hx (d_pos q L n).le))

theorem eventually_close {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout)
    (he:C.ε₀≤1/16) (hArcCap:C.Crot≤C.Carc) (hPairCap:C.Carc≤C.Cpair):
    ∃δ>0,∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H Ccap Rpair CpRaw Cgrow E ψ w ε:ℝ},H∈Ioc (0:ℝ) 1 → ε≤δ → r.Ta+w<C.Tplus →
      Prepared h C.BRef (r.orbit r.Ta) ψ →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε ∧
        Proposition44.PairOutput C r h t Rpair CpRaw Cgrow E ∧ Proposition45Parameters.conclusion (H:=t) C h) →
      ∃turn:ℕ→Circle,Matched C r h H turn ∧ Geometry C h H r.orbit (fun n=>turn n*r.baseDirection) :=by
  obtain ⟨δ,hδ,cap⟩:=eventually_with_directions h3 hr B hB hu hd ha hk hK he hArcCap hPairCap
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cap] with L cap
  intro N hq h H Ccap Rpair CpRaw Cgrow E ψ w ε hH accuracy finish hp before
  obtain ⟨turn,hm,hg,_⟩:=cap hH accuracy finish hp before
  exact ⟨turn,hm,hg⟩

end EulerLean.Patch.BootstrapGeometryAtContact
