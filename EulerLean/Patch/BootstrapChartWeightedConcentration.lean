import EulerLean.Patch.BootstrapChartConcentration

/-! The native weighted-to-dose proof of printed4.9, with the same
technical witness as the actual physical chart improvements. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartWeightedConcentration
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic ClusterCorrectedTransport
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapRegimeComparison Definition41
open BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open BootstrapChartConcentration BootstrapChartMaterial
open scoped ENNReal Topology
variable {q L H:ℝ} {N:ℕ} {hq:1<q}

/-- OUTPUT of the genuine current source calculation. In particular the
late lower sign is absent from the entrance interval, and all physical
concentration ages still begin at zero. -/
def ActiveData (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (te S Ccap:ℝ) (n:ℕ) : Prop :=
  let τ:=tau q L n
  let dₙ:=d q L n
  let T:=te+τ*S
  let μ:=canonicalTags h
  let Ue:=fun mode s=>unstable q L n (μ mode) (time te τ s)
  let Δ:=nativeDifference h n te
  let a:=nativeRate h n te
  let Jpre:=(1/τ)*(∫t in 0..te,|unstable q L n (μ 1) t|)
  let ν:=SourceNormalizationExteriorC1.components 0 τ dₙ (μ 1 n)
  let un:=velocity 0 τ dₙ (fun t=>canonicalVelocity ((h.evolution 1).vorticity t))
  AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧
  Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
  (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
  Integrable (fun s=>|Ue 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
  (∀s∈Icc (0:ℝ) S,s≤B.sEnt→|Δ s|≤2*C.hStar) ∧
  (∀s∈Icc B.sEnt S,0<Δ s ∧
    B.cw/2*epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
    CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*B.Cw*epsilon q L n) ∧
  (B.sEnt≤S→Δ S≤C.hStar) ∧
  (S<B.sEnt→(∫s in 0..S,|Ue 1 s|)≤C.BRef*ReferenceBox.width q L n*S+2*C.hStar*S) ∧
  (B.sEnt≤S→(∫s in 0..S,|Ue 1 s|)≤C.BRef*ReferenceBox.width q L n*S+
    2*C.hStar*B.sEnt+4*B.Cw*C.hStar/(B.cw*(lambda/2))) ∧
  te/τ≤1 ∧ Jpre≤2*C.hStar*(te/τ) ∧
  (∀σ∈Icc (0:ℝ) S,
    (∫v in 0..te/τ+σ,|unstable q L n (μ 1) (time 0 τ v)|)=Jpre+(∫s in 0..σ,|Ue 1 s|)) ∧
  RawData q L (C.cstar/32) (2*C.Crot) T n (μ 1) (h.evolution 1).vorticity ∧
  HierarchySourceCurrentWeightedTotalBudgetC1.BudgetData q L (C.cstar/32) (2*C.Crot) (C.cstar/2)
    te S B.sEnt B.cw B.Cw C.hStar (C.BRef*ReferenceBox.width q L n) n (μ 1) (h.evolution 1).vorticity ∧
  HierarchySourceCurrentWeightedAllowanceC1.AllowanceData q L (C.cstar/32) Ccap te S C.BRef n
    (μ 1) (h.evolution 1).vorticity ∧
  (0<T→HierarchySourceConcentrationC1.Concentration (eta q L n) (C.cstar/32) C.Crot (T/τ) ν un)

/-- One chooser feeds the actual native weighted calculation and the
full physical improvements; the event clock never restarts the core. -/
theorem exists_constants {q Cfr:ℝ} (h3:3≤q)
    (base:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (hBase:base.positive) (hB:B.admissible)
    (hfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hU:2*base.hStar≤1/16) (hδstar:base.δstar≤1/16) (hcstar:base.cstar≤1)
    (hArc:base.δarc≤1/128) (hCone:4≤base.c₀*base.Kout) (degrees:Finset ℕ) :
    let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
    ∃Ctech≥1,
      let C:=analyticConstants base Ctech Ccap
      ∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧ Real.log 8≤L ∧
        ∀{N:ℕ}{hq₀:1<q}{h:Pair q L N hq₀}{H:ℝ}{ref:Reference},
        Regime C B ref h H→∀{ψ:ℝ}{v:VortexState},Prepared h C.BRef v ψ→
        (∀{T:ℝ},T∈Icc (0:ℝ) H→∀{n:ℕ},n≤N→∀mode:Fin 2,
          inStage q L N n H C.hStar C.Rout (tags h) mode .chart T→Bounds C h T n mode) ∧
        ∀n:ℕ,n<N→∃(Φ:Phases n)(G:Graphs n),
          ∀{te S:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te→
          0≤S→te+tau q L n*S≤H→
          inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S)→
          At C B h n Φ G te (te+tau q L n*S) ∧
          (∀s∈Icc (0:ℝ) S,BootstrapRegimeComparison.rate h te n Φ s=nativeRate h n te s) ∧
          ActiveData C B h te S Ccap n := by
  dsimp only
  have hδ:=hBase.1
  have hδmax:=hBase.2.1.le
  have hh:=hBase.2.2.1
  have hcs:=hBase.2.2.2.2.1
  obtain ⟨hcw,hcwC,_,_,_,_,_,_,hEnt,hCs,_⟩:=hB
  have hCW:0<B.Cw:=hcw.trans hcwC
  obtain ⟨η0,hη0,hη01,Ctech,hK,hTechnical,Cr,hCr,Ccoef,hCoef,hAll⟩:=
    HierarchySourceCurrentWeightedConcentrationC1.exists_constants h3 hfr hh.le hEnt.le hCW hcw
      (base.cstar/2) 1 base.δloc (base.cstar/32)
      (div_pos hcs (by norm_num)) (by linarith only [hcstar]) zero_lt_one hδ hδmax
      (div_pos hcs (by norm_num)) (by linarith only [hcstar]) degrees
  let Ccap:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr base.hStar B.sEnt B.Cw B.cw lambda
  let C:=analyticConstants base Ctech Ccap
  have hfr0:0≤Cfr:=(zero_le_one.trans (le_max_left _ _)).trans hfr
  have hLambda:=lambda_pos
  have hPhase:0≤2*base.hStar*B.sEnt+4*B.Cw*base.hStar/(B.cw*(lambda/2)):=by positivity
  have hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 lambda≤Ccap:=by
    have he:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPhase : (2:ℝ)≤
      2+(2*base.hStar*B.sEnt+4*B.Cw*base.hStar/(B.cw*(lambda/2)))) hfr0
    simpa only [Ccap,HierarchySourceBudgetSmallC1.sourceAllowance,mul_zero,zero_mul,zero_div,
      add_zero,add_assoc] using add_le_add (le_refl (10:ℝ)) he
  have hCp:0<base.Tplus:=hBase.2.2.2.2.2.2.2.1
  obtain ⟨A,hClock⟩:=eventually_atTop.mp (BootstrapChartClock.eventually_preentry_clock h3 C B
    (add_nonneg hCs.le hCp.le) zero_lt_one)
  refine ⟨Ctech,hK,?_⟩
  intro Lbase
  obtain ⟨L,hLower,hL,hScale,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hSchedule,
    hRefBox,hStatic,hMacro,hQuiet,hErr,hRem,hRefSmall,hCurrent⟩:=hAll (max Lbase A)
  have hLpos:=L_pos_of_log_eight_le hL
  refine ⟨L,(le_max_left _ _).trans hLower,hL,?_⟩
  intro N hq₀ h H ref hb ψ v hp
  have hg:=hb.2.2.choose_spec.2.1
  have hH:=hg.1
  have hChartPast {mode:Fin 2}{n:ℕ}{t u:ℝ} (hut:u≤t)
      (ht:inStage q L N n H C.hStar C.Rout (tags h) mode .chart t):
      inStage q L N n H C.hStar C.Rout (tags h) mode .chart u:=by
    rcases ht with hQ|⟨hn,hPos⟩
    · exact Or.inl hQ
    · exact Or.inr ⟨hn,fun ts hts=>hut.trans (hPos ts hts)⟩
  refine ⟨?_,?_⟩
  · intro T ht n hn mode hChart
    have hMode:mode=0 ∨ n<N:=hChart.imp_right And.left
    by_cases hT:0<T
    · have hGiven:=on_chart hb hp hfr hCap hK hTechnical hL hScale hMargins hEta hU hδstar hcstar
        hArc hCone (fun j=>(hRefBox j).le) hMargin hRem hT ht.2 hn mode hMode
        (fun t ht=>hChartPast ht.2 hChart)
      apply physical_outputs C h h3 mode n ht.1 (ht.2.trans hH.2) (Ccap:=Ccap) ?_ ?_ ?_ ?_ hGiven
      all_goals exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
    · have hT0:T=0:=le_antisymm (le_of_not_gt hT) ht.1
      subst T
      exact at_zero h3 hb.2.1.1 hK hp (fun j=>(hRefBox j).le) (fun j=>(hEta j).2.2.le) hn mode hMode
  · intro n hn
    obtain ⟨Φ,G,hGuards⟩:=current_weighted_guards hb hLpos hn
    refine ⟨Φ,G,?_⟩
    intro te S hOut hS hEnd hChart
    obtain ⟨hAt,hRate,hQuietEvent,hDelta,hWeighted,hTerminal⟩:=hGuards hOut hS hEnd hChart
    refine ⟨hAt,hRate,?_⟩
    have hte:te∈Icc (0:ℝ) H:=
      (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
        hH.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing,Nat.succ_le_iff.mpr hn] using hOut)
    have hPreClock:te/tau q L n≤1:=
      (hClock L ((le_max_right _ _).trans hLower) hb hn te hte
        (fun t ht=>by rw [hOut] at ht;exact (Option.some.inj ht).le)).le
    let τ:=tau q L n
    let T:=te+τ*S
    let μ:=canonicalTags h
    let Ω:=fun mode:Fin 2=>(h.evolution mode).vorticity
    let Ω0:=fun mode:Fin 2=>SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)
    let F:=fun mode:Fin 2=>CanonicalRegularFlow.forward (Ω mode)
    let Y:=fun mode:Fin 2=>CanonicalRegularFlow.inverse (Ω mode)
    have hAllFlow:=fun mode:Fin 2=>on_unit h h3 mode
    have hT0:0≤T:=add_nonneg hte.1 (mul_nonneg (tau_pos q L n).le hS)
    have ht1 (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (hEnd.trans hH.2)⟩
    have hObserved (mode:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
        inStage q L N n H C.hStar C.Rout (tags h) mode .chart t:=by
      fin_cases mode
      · exact Or.inl rfl
      · exact hChartPast ht.2 hChart
    have hBox (mode:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):axes q L n (μ mode) t∈SourceQuietChartClosure.sourceBox:=by
      rw [canonical_axes h h3 mode n (ht1 t ht)]
      exact source_box_of_chart hU hδstar
        ((hg.2.2 mode n hn.le t ⟨ht.1,ht.2.trans hEnd⟩).2.2.2.2.1 (hObserved mode t ht)).1
    have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) (T/τ)):time 0 τ s∈Icc (0:ℝ) T:=by
      simp only [time,zero_add]
      exact ⟨mul_nonneg (tau_pos q L n).le hs.1,
        by simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2⟩
    obtain ⟨Uinit,hUinit,hDisk⟩:=prepared_chart_disks hp hn.le 1 (Or.inr hn) (fun j=>(hRefBox j).le)
    have hGiven:=hCurrent zero_lt_one le_rfl hn.le hte.1 hS (hEnd.trans hH.2) hPreClock Ω Ω0 F Y
      (fun mode=>(hAllFlow mode).1) (fun mode=>(hAllFlow mode).2.1)
      (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
      (fun mode=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) μ (initial h)
      (fun mode k _ i=>(hAllFlow mode).2.2 k i |>.1)
      (fun mode=>Eventually.of_forall fun x=>congrFun (initial_partition h mode) x)
      (fun mode k _ i=>(disk_properties h mode k i).1 1)
      (fun mode k _ i=>(disk_properties h mode k i).1 ⊤)
      (fun mode k _ i=>Eventually.of_forall (disk_properties h mode k i).2.1)
      (fun mode k _ i=>(disk_properties h mode k i).2.2.1)
      (fun mode k _ i=>(disk_properties h mode k i).2.2.2)
      (fun mode k _ i=>(hAllFlow mode).2.2 k i |>.2.1)
      (fun mode t ht k hk i=>macro_carrier hb mode ⟨ht.1,ht.2.trans hEnd⟩ hk i)
      (fun t ht k hk l=>BootstrapChartGap.same_index_source_gap hb hArc hCone 1
        ⟨ht.1.le,ht.2.le.trans hEnd⟩ (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))) l)
      hBox
      (fun mode s hs i=>normalized_chart_carrier hb mode hn.le
        ⟨(hTime s hs).1,(hTime s hs).2.trans hEnd⟩ (hObserved mode _ (hTime s hs)) i)
      (fun t ht=>chart_variance hb 1 hn.le ⟨ht.1,ht.2.trans hEnd⟩ (hObserved 1 t ht))
      (R L n:Plane) Uinit 0 hUinit hDisk (epsilon q L n) (epsilon_pos hLpos q n)
      hQuietEvent (fun s hs _=>(hDelta s hs).trans
        (by change base.hStar≤2*base.hStar;linarith only [hh])) hWeighted hTerminal
    obtain ⟨⟨⟨hCore,hBudget⟩,hAllowance⟩,hConc⟩:=hGiven
    obtain ⟨hAC,hDeltaAC,hCoeffC,hCoeffI,hLowerCoeff,hJet,hUI,hEarly,hLate,hSplit,hPre,hAge,hRaw,hDefect⟩:=hCore
    have hPreDose:(1/τ)*(∫t in 0..te,|unstable q L n (μ 1) t|)≤2*C.hStar*(te/τ):=by
      have hDose:=compact_unstable_dose hb hT0 hEnd hn.le 1 (hObserved 1) hRaw
        (te/τ) ⟨div_nonneg hte.1 (tau_pos q L n).le,
          (div_le_div_iff_of_pos_right (tau_pos q L n)).mpr
            (le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS))⟩
      have he:=hSplit 0 ⟨le_rfl,hS⟩
      simp only [add_zero,intervalIntegral.integral_same] at he
      rwa [he] at hDose
    refine ⟨hDeltaAC,hCoeffC,hCoeffI,hLowerCoeff,hUI,?_,?_,hTerminal,hEarly,hLate,hPreClock,
      hPreDose,hSplit,hRaw,hBudget,hAllowance,hConc⟩
    · intro s hs _
      exact (hDelta s hs).trans (by change base.hStar≤2*base.hStar;linarith only [hh])
    · intro s hs
      have hLower:0<CurrentWeightedDifferenceIntegral.weight (nativeRate h n te) s*nativeDifference h n te s:=
        (mul_pos (div_pos hcw (by norm_num)) (epsilon_pos hLpos q n)).trans_le (hWeighted s hs).1
      have hSign:0<nativeDifference h n te s:=
        (mul_pos_iff_of_pos_left (show 0<CurrentWeightedDifferenceIntegral.weight (nativeRate h n te) s from
          Real.exp_pos _)).mp hLower
      exact ⟨hSign,(hWeighted s hs).1,(hWeighted s hs).2⟩

end EulerLean.Patch.BootstrapChartWeightedConcentration
