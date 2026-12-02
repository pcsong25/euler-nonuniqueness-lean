import EulerLean.Patch.BootstrapRetainedPhaseExtension

/-! Continuous actual A, U, V, lifted phase and offset up to a strictly
later physical time. Local forward charts control all six real coordinates
on the entire prefix and retain the originally supplied continuous lifts. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapContinuedParameters
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapFiniteSections BootstrapRegimeGeometry
open BootstrapRegimeComparison BootstrapSectionTimes Definition41 BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open FullChartSmooth ForwardChart LocalChart
open scoped Topology

variable {q L H:ℝ} {n N:ℕ} {hq:1<q} {h:Pair q L N hq}

theorem on_right {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hEnd:H<1)
    (hc:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart H) (Φ:Phases n) (old:PhaseData h n Φ H):
    ∃U∈Ioc H (1:ℝ),∃Ψ:Phases n,PhaseData h n Ψ U ∧
      (∀j m,EqOn (Ψ j m) (Φ j m) (Iic H)) ∧
      ∀(j:Fin (n+1)) (m:Fin 2),ContinuousOn (actualParameters q L (tags h m) j (Ψ j m)) (Icc (0:ℝ) U):=by
  obtain ⟨U₀,h₀,Ψ,hΨ,keep,_⟩:=BootstrapRetainedPhaseExtension.on_right hg hu hδ hEnd hc Φ old
  let γ:=fun (j:Fin (n+1)) (m:Fin 2)=>axes q L j (tags h m)
  have hH:=hg.2.2.choose_spec.2.1.1
  have hdom (j:Fin (n+1)) (m:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) H):γ j m t∈physicalDomain (Φ j m t):=by
    have hab:=((BootstrapCoarserCharts.chart_rows hg hu hδ le_rfl hc old j) t ht m).2.1
    let p:=actualParameters q L (tags h m) j (Φ j m) t
    have hp:p∈parameterDomain (Φ j m t):=source_box_mem_parameterDomain _ _ hab
      (by change |Φ j m t-Φ j m t|≤Real.pi/8;simp;positivity)
    have eq:γ j m t=inverseTuple p:=(old j m).2.2 t ht
    rw [eq]
    exact inverseTuple_mem_physicalDomain _ _ hp
  have near:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀(j:Fin (n+1)) (m:Fin 2),γ j m t∈physicalDomain (Φ j m H):=
    eventually_all.mpr fun j=>eventually_all.mpr fun m=>((axes_continuous h hg.1 m j) H hH).eventually
      ((isOpen_physicalDomain _).mem_nhds (hdom j m H ⟨hH.1,le_rfl⟩))
  obtain ⟨U₁,h₁,future⟩:=right_interval hH.1 hEnd near
  let U:=min U₀ U₁
  have hs:Icc (0:ℝ) U⊆Icc 0 U₀:=Icc_subset_Icc le_rfl (min_le_left ..)
  have hu1:U≤1:=(min_le_left ..).trans h₀.2
  refine ⟨U,⟨lt_min h₀.1 h₁.1,hu1⟩,Ψ,fun j m=>⟨(hΨ j m).1.mono hs,(hΨ j m).2.1,
    fun t ht=>(hΨ j m).2.2 t (hs ht)⟩,keep,?_⟩
  intro j m
  have cg:ContinuousOn (γ j m) (Icc (0:ℝ) U):=(axes_continuous h hg.1 m j).mono (Icc_subset_Icc le_rfl hu1)
  have shape:ContinuousOn (fun t=>(forward 0 (γ j m t)).1) (Icc (0:ℝ) U):=by
    intro t ht
    obtain ⟨θ,hθ⟩:∃θ:ℝ,γ j m t∈physicalDomain θ:=by
      rcases le_or_gt t H with hle|lt
      · exact ⟨Φ j m t,hdom j m t ⟨ht.1,hle⟩⟩
      · exact ⟨Φ j m H,future t ⟨lt.le,ht.2.trans (min_le_right ..)⟩ j m⟩
    have hf:=((contDiffOn_forward_physicalDomain θ).continuousOn _ hθ).continuousAt ((isOpen_physicalDomain θ).mem_nhds hθ)
    exact (hf.comp_continuousWithinAt (cg t ht)).fst
  exact shape.prodMk (((hΨ j m).1.mono hs).prodMk cg.snd)

end EulerLean.Patch.BootstrapContinuedParameters
