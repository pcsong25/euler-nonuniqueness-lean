import EulerLean.Patch.BootstrapInitialGeometryNeighborhood
import EulerLean.Patch.BootstrapInitialReceiverNeighborhood
import EulerLean.Patch.BootstrapQuietFaceAlternative

/-! Proposition 4.6 at the original physical zero. A quiet parameter on
a shooting face is recorded immediately. Every interior quiet parameter
has a genuine positive common regime and one set of material paths for
the initially active receiver, including the finite cutoff with no receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialWholeRegime
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry BootstrapRegimeComparison
open BootstrapSectionTimes Definition41 BootstrapCommonGraphs BootstrapStageNeighborhood BootstrapInitialStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology

variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:BootstrapRegimeGeometry.Constants}
  {B:BootstrapRegimeComparison.Constants} {r:Reference} {ψ:ℝ}

/-- A common physical prefix for the prepared pair, including its measured
first receiver and its one choice of real phase and all coarser graphs. -/
structure Prefix (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (r:Reference) (h:Pair q L N hq) (ψ T:ℝ):Prop where
  quiet : ∀t∈Icc (0:ℝ) T,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n
  sections : ∀H∈Icc (0:ℝ) T,BeforeCrossing C h H
  matched : ∀H∈Icc (0:ℝ) T,Matched C r h H (fun _=>Circle.exp ψ)
  geometry : ∀H∈Icc (0:ℝ) T,Geometry C h H r.orbit (fun _=>Circle.exp ψ*r.baseDirection)
  receiver : ∀n<N,n+1=N → ∃(Φ:Phases n)(G:Graphs n),
    PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G 0=0 ∧ ∀t∈Icc (0:ℝ) T,At C B h n Φ G 0 t

theorem regime {T H:ℝ} (h3:3≤q) (hr:r.valid C) (hB:B.admissible) (data:Prefix C B r h ψ T)
    (hH:H∈Icc (0:ℝ) T):Regime C B r h H:=by
  refine ⟨h3,hr,fun _=>Circle.exp ψ,data.matched H hH,data.geometry H hH,hB,?_⟩
  intro n hn
  by_cases first:n+1=N
  · obtain ⟨Φ,G,_,path⟩:=data.receiver n hn first
    exact ⟨Φ,G,fun te t ht active=>by
      obtain ⟨_,rfl⟩:=donor (data.sections H hH) active
      exact path t ⟨ht.1,ht.2.trans hH.2⟩⟩
  · exact ⟨fun _ _ _=>0,fun _ _ _ _=>0,fun _ _ _ active=>(first (donor (data.sections H hH) active).1).elim⟩

private theorem join (g:∀ᶠH in 𝓝[Icc (0:ℝ) 1] 0,Matched C r h H (fun _=>Circle.exp ψ) ∧
      Geometry C h H r.orbit (fun _=>Circle.exp ψ*r.baseDirection))
    (quiet:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n)
    (sections:∀ᶠH in 𝓝[Icc (0:ℝ) 1] 0,BeforeCrossing C h H)
    (recv:∀n<N,∃U∈Ioc (0:ℝ) 1,∃(Φ:Phases n)(G:Graphs n),
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G 0=0 ∧ ∀t∈Icc (0:ℝ) U,At C B h n Φ G 0 t):
    ∃T∈Ioc (0:ℝ) 1,Prefix C B r h ψ T:=by
  obtain ⟨U,hU,common⟩:=right_interval (T:=0) le_rfl zero_lt_one (g.and (quiet.and sections))
  have make {T:ℝ} (ht:0<T) (htu:T≤U) (active:∀n<N,n+1=N → ∃(Φ:Phases n)(G:Graphs n),
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G 0=0 ∧ ∀t∈Icc (0:ℝ) T,At C B h n Φ G 0 t):
      ∃T∈Ioc (0:ℝ) 1,Prefix C B r h ψ T:=
    ⟨T,⟨ht,htu.trans hU.2⟩,fun t h=>(common t ⟨h.1,h.2.trans htu⟩).2.1,
      fun t h=>(common t ⟨h.1,h.2.trans htu⟩).2.2,fun t h=>(common t ⟨h.1,h.2.trans htu⟩).1.1,
      fun t h=>(common t ⟨h.1,h.2.trans htu⟩).1.2,active⟩
  by_cases hN:N=0
  · exact make hU.1 le_rfl (fun n hn _=>False.elim (by omega))
  obtain ⟨V,hV,Φ,G,zero,atTime⟩:=recv (N-1) (by omega)
  refine make (lt_min hU.1 hV.1) (min_le_left U V) ?_
  intro n _ first
  obtain rfl: n=N-1:=by omega
  exact ⟨Φ,G,zero,fun t ht=>atTime t ⟨ht.1,ht.2.trans (min_le_right U V)⟩⟩

theorem restrict {T U:ℝ} (p:Prefix C B r h ψ U) (ht:T≤U):Prefix C B r h ψ T:=by
  have sub:Icc (0:ℝ) T⊆Icc 0 U:=Icc_subset_Icc le_rfl ht
  refine ⟨fun t h=>p.quiet t (sub h),fun t h=>p.sections t (sub h),fun t h=>p.matched t (sub h),
    fun t h=>p.geometry t (sub h),?_⟩
  intro n hn first
  obtain ⟨Φ,G,z,path⟩:=p.receiver n hn first
  exact ⟨Φ,G,z,fun t h=>path t (sub h)⟩

/-- Every prepared pair has its singleton regime. A physical quiet
history within the closed reference box on any positive interval gives
a positive common prefix, including equality at physical zero. -/
theorem eventually_weak {q κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (h3:3≤q)
    (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants) (r:Reference)
    (hr:r.valid C) (hB:B.admissible) (hcs:C.cstar=1/8) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (hε:C.ε₀≤1)
    (hpatch:∀st,1≤C.patchAllowance st) (hCA:C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)|)
    (hw:B.κ=κ) (hl:B.Λ=(selected hκ hκmax).Λ) (hCg:(selected hκ hκmax).Cg≤B.Cg):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Prepared h C.BRef (r.orbit r.Ta) ψ →
      Regime C B r h 0 ∧ ∀U∈Ioc (0:ℝ) 1,
        (∀t∈Icc (0:ℝ) U,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n) →
        ∃T∈Ioc (0:ℝ) U,Prefix C B r h ψ T:=by
  filter_upwards [BootstrapInitialRegime.eventually_zero h3 hr hpatch hB,
    BootstrapInitialGeometryNeighborhood.eventually_physical h3 C r hr B hcs hu hd ha hk hK hε (hpatch .chart) (hpatch .pair) hCA,
    BootstrapInitialReceiverNeighborhood.eventually_on_right hκ hκmax h3 C B hr.1 hB hcs hu hd ha hk hw hl hCg]
    with L zero physical recv
  intro N hq h ψ prep
  have reg:=zero prep
  refine ⟨reg,?_⟩
  intro U hU closed
  have qNear:=BootstrapInitialChartNeighborhood.near_of_prefix hU.1 closed
  have geom:=physical reg prep qNear
  have options:=near_zero (C:=C) prep h3 hr.1.2.2.1
  obtain ⟨V,hV,p⟩:=join (C:=C) (B:=B) (r:=r) geom qNear options (fun n hn=>recv reg prep hn)
  exact ⟨min V U,⟨lt_min hV.1 hU.1,min_le_right ..⟩,restrict p (min_le_left ..)⟩

/-- A physical shooting face at the initial instant, or a positive
common prefix on which all original quiet bounds are strictly interior. -/
theorem face_or_interior (reg:Regime C B r h 0)
    (seed:∀U∈Ioc (0:ℝ) 1,(∀t∈Icc (0:ℝ) U,∀n≤N,|unstable q L n (tags h 0) t|≤C.BRef*ReferenceBox.width q L n) →
      ∃T∈Ioc (0:ℝ) U,Prefix C B r h ψ T):
    BootstrapQuietFaceAlternative.Face C h 0 ∨
      ∃T∈Ioc (0:ℝ) 1,Prefix C B r h ψ T ∧ ∀t∈Icc (0:ℝ) T,∀n≤N,
        |unstable q L n (tags h 0) t|<C.BRef*ReferenceBox.width q L n:=by
  rcases BootstrapQuietFaceAlternative.on_regime reg with face|qNear
  · exact Or.inl face
  obtain ⟨U,hU,strict⟩:=right_interval (T:=0) le_rfl zero_lt_one qNear
  obtain ⟨T,hT,p⟩:=seed U hU (fun t ht n hn=>(strict t ht n hn).le)
  exact Or.inr ⟨T,⟨hT.1,hT.2.trans hU.2⟩,p,fun t ht=>strict t ⟨ht.1,ht.2.trans hT.2⟩⟩

end EulerLean.Patch.BootstrapInitialWholeRegime
