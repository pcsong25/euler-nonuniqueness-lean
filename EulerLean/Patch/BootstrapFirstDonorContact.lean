import EulerLean.Patch.BootstrapCappedStoredEntrance
import EulerLean.Patch.BootstrapCappedEventAge
import EulerLean.Patch.BootstrapComparisonAtSupremum
import EulerLean.Patch.BootstrapComparisonDonorEntrance

/-! At the first physical outgoing event of the adjacent donor there are no
old active receiver times. The full preliminary discrepancy and the original
donor schedule instead pass to this event from all strictly earlier prefixes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFirstDonorContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 BootstrapSectionTimes Definition41 BootstrapSectionRestriction
open BootstrapJointMaterialAtSupremum BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open BootstrapCappedPresectionClock

private theorem past {q L H t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {C:BootstrapRegimeGeometry.Constants}
    (h3:3≤q) (hH:H∈Icc (0:ℝ) 1) (ht:t∈Ico (0:ℝ) H) (hit:outgoing q L N n H C.hStar C.Rout (tags h)=some H):Before C h n t t:=by
  refine ⟨⟨ht.1,le_rfl⟩,?_⟩
  intro v hv
  rw [outgoing_prefix h h3 ht.1 hH ht.2.le] at hv
  obtain ⟨eq,le⟩:=clip_some.mp hv
  exact (ht.2.trans_le (Option.some.inj (hit.symm.trans eq)).le).le

theorem eventually_at_contact {κ q:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (r:Reference) (hr:r.valid C) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (B:Constants) (hB:B.admissible) (hcs:C.cstar=1/8) (hw:B.κ=κ)
    (hΛ:B.Λ=(BootstrapCommonGraphs.selected hκ hκmax).Λ) (hclock:BootstrapStrictEventClock.coefficient B.Csched C.Tplus≤B.Cclock):
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ} {Φ:Phases n} {G:Graphs n},
    H∈Ioc (0:ℝ) 1 → H≤T → Paths h hκ K B n H T Φ G → (∀t∈Ico (0:ℝ) H,Regime C B r h t) →
    BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
    outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some H →
    Strict C B h H 0 Φ G ∧ H/tau q L n<B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n ∧ At C B h n Φ G H H:=by
  dsimp only
  let tol:=BootstrapComparisonDonorEntrance.entranceAllowance B
  have htol:0<tol:=lt_min zero_lt_one (lt_min (hB.1.trans hB.2.1) (lt_min (div_pos hB.2.2.1 (by norm_num)) hB.2.2.2.1))
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  filter_upwards [BootstrapCappedStoredEntrance.eventually_small hκ hκmax h3 C r hr hu hδ ha hk B hB hcs hw hΛ tol htol,
    BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 hr.1.2.2.1,BootstrapComparisonEarlyAmplitude.eventually_epsilon_lt h3 zero_lt_one,
    eventually_ge_atTop (Real.log 8),BootstrapCappedEventAge.eventually_price h3 hCs] with L entry small one hl price
  intro N n hq h H T Φ G hH hT p old hz hm hn hit
  let W:=PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have sub:=Icc_subset_Icc (le_refl (0:ℝ)) hT
  let par:=fun m:Fin 2=>actualParameters q L (tags h m) n (Φ (Fin.last n) m)
  have cp (m:Fin 2):ContinuousOn (par m) (Icc 0 H):=(p.lift.parameters (Fin.last n) m).mono sub
  have cW:ContinuousOn W (Icc 0 H):=(((cp 1).sub (cp 0)).norm.add
    (((continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul ((cp 1).snd.snd.sub (cp 0).snd.snd)).norm)).add (p.coordinate.mono sub)
  have oldPay (t:ℝ) (ht:t∈Ico (0:ℝ) H):=entry (old t ht) hz hm hn (past h3 unit ht hit)
    (BootstrapComparisonOpenness.phase_mono p.lift.phase (ht.2.le.trans hT)) (p.graphs t ⟨ht.1,ht.2.le.trans hT⟩)
  have cl:=closure_Ico hH.1.ne
  have endmem:H∈closure (Ico (0:ℝ) H):=cl ▸ right_mem_Icc.mpr hH.1.le
  have wH:W H≤tol*epsilon q L n:=le_on_closure oldPay (cl ▸ cW) continuousOn_const endmem
  have sched (t:ℝ) (ht:t∈Ico (0:ℝ) H):t≤(B.Csched+C.Tplus)*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j)):=
    (BootstrapCappedPresectionClock.schedule (old t ht) hl hn (past h3 unit ht hit)).2.2
  have age:=price (le_on_closure sched continuousOn_id continuousOn_const endmem)
  have hL:0<L:=L_pos_of_log_eight_le hl
  have hfac:0≤L*((n:ℝ)+2)^2*timeRatio q L n:=by positivity [timeRatio_pos q L n]
  have ag:H/tau q L n<B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n:=age.trans_le (by
    have bound:=mul_le_mul_of_nonneg_right hclock hfac
    simpa only [BootstrapStrictEventClock.coefficient,mul_assoc] using bound)
  have st:=BootstrapComparisonDonorEntrance.strict_of_entrance h3 hl hB (small n) (one n) wH
  refine ⟨st,ag,?_⟩
  apply BootstrapComparisonOpenness.at_of_strict (BootstrapComparisonOpenness.phase_mono p.lift.phase hT)
    (fun v hv=>p.graphs v ⟨hH.1.le.trans hv.1,hv.2.trans hT⟩) _ _ ag.le
  · simp [Analytic,Set.Icc_self]
  · simpa only [sub_self,zero_div] using st

end EulerLean.Patch.BootstrapFirstDonorContact
