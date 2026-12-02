import EulerLean.Patch.BootstrapGeometryAtContact
import EulerLean.Patch.BootstrapSectionRightPersistence

/-! Actual physical geometry on a right neighborhood of an arbitrary
positive contact. The quiet shooting bound is retained as a WEAK bound on
the supplied physical right interval, so touches of its closed box remain
admissible. Original measured sections and directions are preserved. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGeometryRightNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapChartAllowanceUniform BootstrapStaticCompatibility BootstrapArcParametersAll BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

/-- The literal physical rows at one time with the reached section
options fixed at H. No geometric conclusion is hidden in this name. -/
private def Row (C:Constants) (r:Reference) (h:Pair q L N hq) (H:ℝ) (turn:ℕ→Circle) (t:ℝ) (mode:Fin 2) (n:ℕ):Prop:=
    let μ := tags h mode n
    let dₙ := d q L n
    let age := t/tau q L n
    let pos := positive q L N n H C.hStar C.Rout (tags h)
    let out := outgoing q L N n H C.hStar C.Rout (tags h)
    let atStage := inStage q L N n H C.hStar C.Rout (tags h) mode
    age ≤ (eta q L n)^(-1/2 : ℝ) ∧
    (∀ i : Fin 4, SourceEssentialSupport.essentialSupport (μ i t) ⊆
      Metric.ball (reference h mode t + (R L n : Plane)) (C.δloc * R L n)) ∧
    (∀ st : Stage, atStage st t → ∀ i : Fin 4,
      BootstrapPatchQuantity.quantity dₙ (eta q L n) age (μ i t) ≤ 2*C.patchAllowance st) ∧
    ((atStage .chart t ∨ atStage .arc t) → ∀ i : Fin 4,
      SourceEssentialSupport.essentialSupport (μ i t) ⊆ Metric.ball (center (μ i t)) ((C.cstar/32)*dₙ)) ∧
    (atStage .chart t → ChartBounds C h mode n t) ∧
    (atStage .arc t → ∀ te, pos = some te → ArcBounds C h r.orbit n te t) ∧
    (atStage .pair t → ∀ to_, out = some to_ →
      PairBounds C h (turn n*r.baseDirection) n to_ t ∧ ∀ i : Fin 4,
      SourceEssentialSupport.essentialSupport (μ i t) ⊆ Metric.ball (center (μ i t)) (pairRadius h n to_ * dₙ))

private def Slice (C:Constants) (r:Reference) (h:Pair q L N hq) (H:ℝ) (turn:ℕ→Circle) (t:ℝ):Prop:=
  ∀mode:Fin 2,∀n≤N,Row C r h H turn t mode n

private theorem stage_back {H t:ℝ} (hH:0≤H) (later:H≤t) {n:ℕ} (hn:n≤N)
    (mode:Fin 2) (st:Stage)
    (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st t):
    inStage q L N n H C.hStar C.Rout (tags h) mode st H:=by
  have pos (u:ℝ) (hu:positive q L N n H C.hStar C.Rout (tags h)=some u):u≤H:=
    ((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH (tags h) (N-n)).1 u
      (by simpa only [positive,if_pos hn] using hu)).2
  have out (u:ℝ) (hu:outgoing q L N n H C.hStar C.Rout (tags h)=some u):u≤H:=
    ((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH (tags h) (N-n)).2 u
      (by simpa only [outgoing,if_pos hn] using hu)).2
  cases st with
  | chart =>exact hs.imp id (fun hr=>⟨hr.1,fun u hu=>later.trans (hr.2 u hu)⟩)
  | arc =>
    obtain ⟨hm,hn,⟨u,_,hu⟩,post⟩:=hs
    exact ⟨hm,hn,⟨u,pos u hu,hu⟩,fun v hv=>later.trans (post v hv)⟩
  | pair =>
    obtain ⟨hm,u,_,hu⟩:=hs
    exact ⟨hm,u,out u hu,hu⟩

private theorem extend {H V:ℝ} (hH:H∈Icc (0:ℝ) 1) (hV:V∈Icc H 1) (turn:ℕ→Circle)
    (geo:Geometry C h H r.orbit (fun n=>turn n*r.baseDirection))
    (same:∀n≤N,positive q L N n V C.hStar C.Rout (tags h)=positive q L N n H C.hStar C.Rout (tags h) ∧
      outgoing q L N n V C.hStar C.Rout (tags h)=outgoing q L N n H C.hStar C.Rout (tags h))
    (near:∀t∈Icc H V,Slice C r h H turn t):
    Geometry C h V r.orbit (fun n=>turn n*r.baseDirection):=by
  refine ⟨⟨hH.1.trans hV.1,hV.2⟩,geo.2.1,?_⟩
  intro mode n hn t ht
  have rows:Slice C r h H turn t:=by
    by_cases earlier:t≤H
    · exact fun mode n hn=>geo.2.2 mode n hn t ⟨ht.1,earlier⟩
    · exact near t ⟨(lt_of_not_ge earlier).le,ht.2⟩
  simpa only [Row,inStage,(same n hn).1,(same n hn).2] using rows mode n hn

/-- Physical continuation through all sufficiently close larger
horizons, with one retained measured direction function. The quiet box is
closed: only its actual weak values on the supplied right interval enter. -/
theorem eventually_on_prefix {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hd:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout)
    (he:C.ε₀≤1/16) (hArcCap:C.Crot≤C.Carc) (hPairCap:C.Carc≤C.Cpair):
    ∃δ>0,∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H U Ccap Rpair CpRaw Cgrow E ψ w ε:ℝ},H∈Ioo (0:ℝ) 1 → U∈Ioc H (1:ℝ) →
      ε≤δ → r.Ta+w<C.Tplus → Prepared h C.BRef (r.orbit r.Ta) ψ → Regime C B r h H →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε ∧
        Proposition44.PairOutput C r h t Rpair CpRaw Cgrow E ∧ Proposition45Parameters.conclusion (H:=t) C h) →
      (∀t∈Icc H U,∀n≤N,|unstable q L n (tags h 0) t|≤
        C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2)) →
      ∃V∈Ioc H U,∃turn:ℕ→Circle,∀v∈Icc H V,
        Matched C r h v turn ∧ Geometry C h v r.orbit (fun n=>turn n*r.baseDirection):=by
  classical
  obtain ⟨δ,hδ,close⟩:=BootstrapGeometryAtContact.eventually_with_directions h3 hr B hB hu hd ha hk hK he hArcCap hPairCap
  refine ⟨δ,hδ,?_⟩
  filter_upwards [close,BootstrapCommonChartContact.eventually_from_prefixes h3 hr B hB hu hd ha hk,
    BootstrapArcAtAnyContact.eventually_near h3 hr B hB hu hd ha hk,
    BootstrapNewOutgoingState.eventually_distinct h3 hr B hu hd,eventually_ge_atTop (0:ℝ)]
    with L close charts arcs different hL
  intro N hq h H U Ccap Rpair CpRaw Cgrow E ψ w ε hH hU accuracy finish hp reg before quiet
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2.le⟩
  have hH':H∈Ioc (0:ℝ) 1:=⟨hH.1,hH.2.le⟩
  have sub:Icc H (1:ℝ)⊆Icc (0:ℝ) 1:=Icc_subset_Icc hH.1.le le_rfl
  have old:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOnRegime C r h t w ε:=
    fun t ht=>⟨(before t ht).1,(before t ht).2.1,(before t ht).2.2.1⟩
  have oldcharts:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap:=
    fun t ht=>⟨(before t ht).1,(before t ht).2.1⟩
  have zero:=BootstrapDonorImpulse.initiallyZero_of_prepared reg hp
  obtain ⟨turn,hm,geo,past,newPairs⟩:=close hH' accuracy finish hp before
  have distinct (n:ℕ) (hn:n<N):¬(positive q L N n H C.hStar C.Rout (tags h)=some H ∧
      outgoing q L N n H C.hStar C.Rout (tags h)=some H):=fun hits=>different hH' hn oldcharts hits.1 hits.2
  have packets:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧ ArcOutput C r h t ∧
      Proposition44.PairOutput C r h t Rpair CpRaw Cgrow E:=fun t ht=>
    ⟨(before t ht).1,(before t ht).2.1,(before t ht).2.2.1.1,(before t ht).2.2.2.1⟩
  have quantity (mode:Fin 2) (n:ℕ) (hn:n≤N) (st:Stage)
      (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st H) (i:Fin 4):
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (H/tau q L n) (tags h mode n i H)≤C.patchAllowance st:=
    BootstrapAllContactPatch.quantity_at_contact h3 hr.1 hArcCap hPairCap hH' distinct packets mode hn st hs i
  have nearQuiet:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,∀n≤N,|unstable q L n (tags h 0) t|≤
      C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU.1)] with t ht htU
    exact quiet t ⟨ht.1,htU.le⟩
  have nearOne (mode:Fin 2) (j:Fin (N+1)):
      ∀ᶠt in 𝓝[Icc H (1:ℝ)] H,Row C r h H turn t mode j:=by
    let n:ℕ:=j
    have hn:n≤N:=Nat.le_of_lt_succ j.isLt
    let compactRadius:ℝ:=(C.cstar/32)*d q L n
    let Rcore:Stage→ℝ:=fun st=>match st with
      | .chart | .arc=>compactRadius
      | .pair=>(outgoing q L N n H C.hStar C.Rout (tags h)).map (fun tout=>pairRadius h n tout*d q L n) |>.getD 0
    have previous:=geo.2.2 mode n hn H ⟨hH.1.le,le_rfl⟩
    have nearP (st:Stage):∀ᶠt in 𝓝[Icc H (1:ℝ)] H,
        inStage q L N n H C.hStar C.Rout (tags h) mode st H → Patches C h mode n st (Rcore st) t:=by
      by_cases hs:inStage q L N n H C.hStar C.Rout (tags h) mode st H
      · have cap:0<C.patchAllowance st:=by
          obtain ⟨_,_,_,_,_,_,_,_,hrot,harc,hpair,_⟩:=hr.1
          cases st with | chart=>exact hrot | arc=>exact harc | pair=>exact hpair
        have core:∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode n i H)⊆
            Metric.ball (center (tags h mode n i H)) (Rcore st):=by
          cases st with
          | chart=>exact previous.2.2.2.1 (Or.inl hs)
          | arc=>exact previous.2.2.2.1 (Or.inr hs)
          | pair=>
            have hsCopy:=hs
            obtain ⟨_,tout,_,hit⟩:=hsCopy
            simpa only [Rcore,hit,Option.map_some,Option.getD_some] using (previous.2.2.2.2.2.2 hs tout hit).2
        exact ((patches_near reg hL mode hn ⟨hH.1.le,le_rfl⟩ st cap
          (fun i=>⟨quantity mode n hn st hs i,core i⟩)).filter_mono (nhdsWithin_mono _ sub)).mono (fun t ht _=>ht)
      · exact .of_forall (fun _ hs'=>False.elim (hs hs'))
    let _:Fintype Stage:={elems:={.chart,.arc,.pair},complete:=by intro st;cases st<;>simp}
    have nearChart:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,
        inStage q L N n H C.hStar C.Rout (tags h) mode .chart H →
          (mode=0 → |unstable q L n (tags h mode) t|≤C.BRef*(tau q L n*(Scales.h L)^beta q+(eta q L n)^2)) →
          ChartBounds C h mode n t:=by
      by_cases hs:inStage q L N n H C.hStar C.Rout (tags h) mode .chart H
      · obtain ⟨W,hW,good⟩:=charts hH hp oldcharts mode hn hs
        have nearDomain:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,
            InChart C h mode n t ∧ IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
              (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C.CW:=by
          filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hW.1)] with t ht htW
          exact good t ⟨ht.1,htW.le⟩
        have rows:=(BootstrapChartAtAnyContact.from_prefixes h3 hr.1 hH' (fun t ht=>(before t ht).2.1) mode hn hs).2.2.2
        filter_upwards [nearDomain,rows.filter_mono (nhdsWithin_mono _ sub)] with t dom row
        intro _ qrow
        exact ⟨dom.1,row.1.le,row.2.1.le,(by simpa only [mul_assoc] using row.2.2.le),qrow,dom.2.1,dom.2.2.le⟩
      · exact .of_forall (fun _ hs'=>False.elim (hs hs'))
    have nearArc:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,
        inStage q L N n H C.hStar C.Rout (tags h) mode .arc H →
          ∀ts,positive q L N n H C.hStar C.Rout (tags h)=some ts → ArcBounds C h r.orbit n ts t:=by
      by_cases hs:inStage q L N n H C.hStar C.Rout (tags h) mode .arc H
      · have mode1:mode=1:=hs.1
        subst mode
        have hsCopy:=hs
        obtain ⟨_,_,⟨ts,_,hit⟩,_⟩:=hsCopy
        filter_upwards [(arcs hH' finish zero hit hs old).filter_mono (nhdsWithin_mono _ sub),self_mem_nhdsWithin]
          with t ht htime
        intro _ u hu
        have eq:u=ts:=Option.some.inj (hu.symm.trans hit)
        subst u
        exact ht htime.1
      · exact .of_forall (fun _ hs'=>False.elim (hs hs'))
    have nearPair:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,
        inStage q L N n H C.hStar C.Rout (tags h) mode .pair H →
          ∀tout,outgoing q L N n H C.hStar C.Rout (tags h)=some tout → PairBounds C h (turn n*r.baseDirection) n tout t:=by
      by_cases hs:inStage q L N n H C.hStar C.Rout (tags h) mode .pair H
      · obtain ⟨_,tout,hto,hit⟩:=hs
        rcases hto.lt_or_eq with earlier|equal
        · have rows:=BootstrapOldPairContact.from_prefixes h3 hr.1 hH' hn earlier hit turn hm
            (fun t ht=>⟨(before t ht).1,(before t ht).2.2.2.1,(before t ht).2.2.2.2⟩)
          filter_upwards [rows.filter_mono (nhdsWithin_mono _ sub)] with t row
          intro _ u hu
          have eq:u=tout:=Option.some.inj (hu.symm.trans hit)
          subst u
          exact ⟨row.1.le,row.2.1.le,row.2.2.1.le,row.2.2.2.1.le,row.2.2.2.2.1.le,row.2.2.2.2.2.le⟩
        · subst tout
          filter_upwards [(newPairs n hn hit).filter_mono (nhdsWithin_mono _ sub),self_mem_nhdsWithin] with t ht htime
          intro _ u hu
          have eq:u=H:=Option.some.inj (hu.symm.trans hit)
          subst u
          exact ht htime.1
      · exact .of_forall (fun _ hs'=>False.elim (hs hs'))
    filter_upwards [eventually_all.mpr nearP,nearChart,nearArc,nearPair,nearQuiet,self_mem_nhdsWithin]
      with t patches chart arc pair quiet ht
    have back (st:Stage) (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st t):=
      stage_back hH.1.le ht.1 hn mode st hs
    obtain ⟨st,hst⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode hH.1.le
    have p:=patches st hst
    refine ⟨p.1,fun i=>(p.2 i).1,?_,?_,?_,?_,?_⟩
    · exact fun st hs i=>((patches st (back st hs)).2 i).2.1.le
    · intro hs i
      rcases hs with hs|hs
      · exact ((patches .chart (back .chart hs)).2 i).2.2
      · exact ((patches .arc (back .arc hs)).2 i).2.2
    · intro hs
      exact chart (back .chart hs) (fun hm=>by subst mode;exact quiet n hn)
    · exact fun hs=>arc (back .arc hs)
    · intro hs tout hit
      refine ⟨pair (back .pair hs) tout hit,?_⟩
      change outgoing q L N n H C.hStar C.Rout (tags h)=some tout at hit
      have radius:Rcore .pair=pairRadius h n tout*d q L n:=by
        simp only [Rcore,hit,Option.map_some,Option.getD_some]
      change ∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
        Metric.ball (center (tags h mode n i t)) (pairRadius h n tout*d q L n)
      rw [←radius]
      exact fun i=>((patches .pair (back .pair hs)).2 i).2.2
  have nearSlices:∀ᶠt in 𝓝[Icc H (1:ℝ)] H,Slice C r h H turn t:=by
    filter_upwards [eventually_all.mpr (fun mode=>eventually_all.mpr (nearOne mode))] with t rows
    intro mode n hn
    exact rows mode ⟨n,Nat.lt_succ_of_le hn⟩
  have nearAll:=nearSlices.and ((BootstrapSectionRightPersistence.all_sections_right (hStar:=C.hStar) (Rout:=C.Rout) h h3 unit).and
    (BootstrapSectionRightPersistence.matched_right h3 unit hm))
  obtain ⟨a,ha,hball⟩:=Metric.mem_nhdsWithin_iff.mp nearAll
  let V:=min (H+a/2) U
  have hV:H<V:=lt_min (lt_add_of_pos_right H (half_pos ha)) hU.1
  have hVU:V≤U:=min_le_right ..
  have good (t:ℝ) (ht:t∈Icc H V):
      Slice C r h H turn t ∧ (∀n≤N,
        positive q L N n t C.hStar C.Rout (tags h)=positive q L N n H C.hStar C.Rout (tags h) ∧
        outgoing q L N n t C.hStar C.Rout (tags h)=outgoing q L N n H C.hStar C.Rout (tags h)) ∧ Matched C r h t turn:=by
    apply hball
    refine ⟨?_,⟨ht.1,ht.2.trans (hVU.trans hU.2)⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have bound:=ht.2.trans (min_le_left (H+a/2) U)
    linarith only [bound,ha]
  refine ⟨V,⟨hV,hVU⟩,turn,?_⟩
  intro v hv
  exact ⟨(good v hv).2.2,extend unit ⟨hv.1,hv.2.trans (hVU.trans hU.2)⟩ turn geo (good v hv).2.1
    (fun t ht=>(good t ⟨ht.1,ht.2.trans hv.2⟩).1)⟩

end EulerLean.Patch.BootstrapGeometryRightNeighborhood
