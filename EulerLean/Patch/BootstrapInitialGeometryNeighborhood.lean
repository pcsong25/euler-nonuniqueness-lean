import EulerLean.Patch.BootstrapInitialChartNeighborhood
import EulerLean.Patch.BootstrapInitialPairNeighborhood
import EulerLean.Patch.BootstrapInitialStageNeighborhood

/-! The finite intersection of all original chart and pair neighborhoods
gives the complete geometric portion of Definition 4.1, with one prepared
top direction and the actual recorded section times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialGeometryNeighborhood
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapSectionTimes BootstrapStageNeighborhood BootstrapInitialStageNeighborhood BootstrapInitialChartNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {r:Reference}

/-- The time and scale used for the finite neighborhood are shared by all
physical tags. In particular this covers the single-finest case N=0. -/
theorem near_all {B:BootstrapRegimeComparison.Constants} {ψ:ℝ} (reg:Regime C B r h 0)
    (prep:Prepared h C.BRef (r.orbit r.Ta) ψ) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hL:0≤L) (hrot:1≤C.Crot)
    (width:∀n:ℕ,C.BRef*ReferenceBox.width q L n<min (1/16) C.hStar) (small:∀n:ℕ,eta q L n≤1)
    (actionSeed:BootstrapFiniteInitialAction.Bounds C h)
    (quiet:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n)
    (finest:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,Patches C h 1 N .pair (pairRadius h N 0*d q L N) t ∧
      PairBounds C h (Circle.exp ψ*r.baseDirection) N 0 t):
    ∀ᶠH in 𝓝[Icc (0:ℝ) 1] 0,Matched C r h H (fun _=>Circle.exp ψ) ∧
      Geometry C h H r.orbit (fun _=>Circle.exp ψ*r.baseDirection):=by
  let physical:=fun (m:Fin 2) (n:ℕ) (t:ℝ)=>Patches C h m n .chart ((C.cstar/32)*d q L n) t ∧ ChartBounds C h m n t
  have near:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀(j:Fin (N+1)) (m:Fin 2),(m=0 ∨ (j:ℕ)<N) → physical m j t:=by
    refine eventually_all.mpr fun j=>eventually_all.mpr fun m=>?_
    by_cases hm:m=0 ∨ (j:ℕ)<N
    · have hn:=Nat.le_of_lt_succ j.isLt
      exact (near_chart reg prep hu hd ha hk hL hrot width (small j) actionSeed m hn hm
        (quiet.mono (fun t qt he=>he ▸ qt j hn))).mono (fun _ h _=>h)
    · exact Eventually.of_forall fun _ p=>(hm p).elim
  obtain ⟨T,hT,all⟩:=right_interval (T:=0) le_rfl zero_lt_one (near.and finest)
  have anchor:=BootstrapInitialSections.matched reg.2.1 prep reg.1
  have z:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  filter_upwards [BootstrapSectionRightPersistence.matched_right reg.1 z anchor,near_zero prep reg.1 reg.2.1.1.2.2.1,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT.1)] with H matched options time hHT
  refine ⟨matched,time,reg.2.1.1,?_⟩
  intro m n hn t ht
  have rls:=rules options hn m ht.1
  have past:=all t ⟨ht.1,ht.2.trans hHT.le⟩
  by_cases hm:m=0 ∨ n<N
  · obtain ⟨p,chart⟩:=past.1 ⟨n,Nat.lt_succ_of_le hn⟩ m hm
    have noPair:¬inStage q L N n H C.hStar C.Rout (tags h) m .pair t:=by
      intro hs
      obtain ⟨hm1,eq⟩:=rls.2.2.mp hs
      rcases hm with h0|hlt
      · exact Fin.zero_ne_one (h0.symm.trans hm1)
      · exact hlt.ne eq
    refine ⟨p.1,fun i=>(p.2 i).1,?_,fun _ i=>(p.2 i).2.2,fun _=>chart,
      fun u=>(rls.2.1 u).elim,fun u=>(noPair u).elim⟩
    intro st hs i
    cases st with
    | chart => exact (p.2 i).2.1.le
    | arc => exact (rls.2.1 hs).elim
    | pair => exact (noPair hs).elim
  · have hm0:m≠0:=fun he=>hm (Or.inl he)
    have m1:m=1:=by fin_cases m <;> simp_all
    have eq:n=N:=le_antisymm hn (le_of_not_gt (fun hlt=>hm (Or.inr hlt)))
    subst m n
    obtain ⟨p,pair⟩:=past.2
    have noChart:=fun hs=>hm (rls.1.mp hs)
    refine ⟨p.1,fun i=>(p.2 i).1,?_,fun s=>(s.elim noChart rls.2.1).elim,fun s=>(noChart s).elim,
      fun s=>(rls.2.1 s).elim,?_⟩
    · intro st hs i
      cases st with
      | chart => exact (noChart hs).elim
      | arc => exact (rls.2.1 hs).elim
      | pair => exact (p.2 i).2.1.le
    · intro _ tout hit
      have top:=top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) N (tags h) ht.1
      obtain rfl:=Option.some.inj (hit.symm.trans top.2.1)
      exact ⟨pair,fun i=>(p.2 i).2.2⟩


theorem eventually_physical {q:ℝ} (h3:3≤q) (C:Constants) (r:Reference) (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (hε:C.ε₀≤1)
    (hrot:1≤C.Crot) (hpair:1≤C.Cpair) (hCA:C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)|):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Regime C B r h 0 →
    Prepared h C.BRef (r.orbit r.Ta) ψ →
    (∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n) →
    ∀ᶠH in 𝓝[Icc (0:ℝ) 1] 0,Matched C r h H (fun _=>Circle.exp ψ) ∧
      Geometry C h H r.orbit (fun _=>Circle.exp ψ*r.baseDirection):=by
  have pos:=hr.1
  obtain ⟨_,_,hh,_,_,_,_,_,_,_,_,_,_,_,_,hRef,_⟩:=pos
  filter_upwards [BootstrapFiniteInitialAction.eventually_all h3 C hr.1 hcs hrot hCA (r.orbit r.Ta),
    BootstrapInitialPairNeighborhood.eventually_finest h3 hr B hu hd ha hk hK hε hpair,
    ReferenceBox.eventually_all_small h3 hRef.le (lt_min (by norm_num:(0:ℝ)<1/16) hh),
    SourceEtaSmall.eventually_all_small h3 zero_lt_one,eventually_ge_atTop (0:ℝ)] with L act pair width small hL
  intro N hq h ψ reg prep quiet
  have mat:Matched C r h 0 (fun _=>Circle.exp ψ):=BootstrapInitialSections.matched hr prep h3
  have top:=pair (turn:=fun _=>Circle.exp ψ) reg mat
  have ac:=act (h:=h) (ψ:=ψ) prep
  exact near_all (ψ:=ψ) reg prep hu hd ha hk hL hrot width.2 (fun n=>(small.2 n).2.2.le) ac quiet top

end EulerLean.Patch.BootstrapInitialGeometryNeighborhood
