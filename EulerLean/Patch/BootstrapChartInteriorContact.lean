import EulerLean.Patch.BootstrapStrictChartCoordinates
import EulerLean.Vortex.SourceQuietChartInterior
import EulerLean.Patch.BootstrapSectionRestriction

/-! The compact chart persists through a first physical contact. The
argument closes the true rotation-saturated source box and locates an open
chart around the limiting axes before reconstructing the original coordinates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartInteriorContact
open Set Filter MeasureTheory Euler Vortex Scales FullChartSmooth BootstrapFinitePair
open BootstrapRegimeGeometry Definition41 BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1
open BootstrapStrictChartCoordinates BootstrapFiniteSections SourceQuietChartClosure
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {h:Pair q L N hq}

private theorem monitors (h:Pair q L N hq) (h3:3≤q) (m:Fin 2) (n:ℕ):
    ContinuousOn (fun t=>|unstable q L n (tags h m) t|) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun t=>|stable q L n (tags h m) t|) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun t=>|action q L n (tags h m) t-1|) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun t=>‖offset q L n (tags h m) t‖) (Icc (0:ℝ) 1):=by
  have cg:=axes_continuous h h3 m n
  have cu:=ContinuousUnstableObservable.continuous_value
  refine ⟨(cu.comp_continuousOn cg.fst).abs,(cu.comp_continuousOn (cg.fst.fst.prodMk cg.fst.snd.neg)).abs,?_,cg.snd.norm⟩
  exact (((Complex.continuous_normSq.comp_continuousOn cg.fst.fst).sub
    (Complex.continuous_normSq.comp_continuousOn cg.fst.snd)).sub continuousOn_const).abs

theorem near {T:ℝ} (h3:3≤q) (hC:C.positive) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (m:Fin 2) (n:ℕ) (ht:T∈Icc (0:ℝ) 1) (box:axes q L n (tags h m) T∈sourceBox)
    (hs:Bounds C h m n T):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,InChart C h m n t:=by
  let γ:=axes q L n (tags h m)
  obtain ⟨hu0,hv0,ha0,hx0⟩:=hs
  have u:|unstable q L n (tags h m) T|<2*C.hStar:=by linarith only [hu0,hC.2.2.1]
  have v:=hv0.trans_lt (half_lt_self hC.2.2.2.1)
  have a:=ha0.trans_lt (half_lt_self hC.2.2.2.1)
  have x:=hx0.trans_lt (half_lt_self hC.2.2.2.1)
  have core:=SourceQuietChartPaths.coordinates box
  have interiorBox:γ T∈interior sourceBox:=SourceQuietChartInterior.mem_interior box (a.trans_le hd)
    (core.1 ▸ u.trans_le hu) (core.2.1 ▸ v.trans_le hd) (x.trans_le hd)
  have cg:=axes_continuous h h3 m n
  obtain ⟨cu,cv,ca,cx⟩:=monitors h h3 m n
  filter_upwards [(cg T ht).eventually (isOpen_interior.mem_nhds interiorBox),
    (cu T ht).eventually_lt continuousWithinAt_const u,(cv T ht).eventually_lt continuousWithinAt_const v,
    (ca T ht).eventually_lt continuousWithinAt_const a,(cx T ht).eventually_lt continuousWithinAt_const x]
    with t hbox hut hvt hat hxt
  have bx:γ t∈sourceBox:=interior_subset hbox
  have hc:=SourceQuietChartPaths.coordinates bx
  obtain ⟨p,hp,_,he⟩:=bx
  refine ⟨⟨p,⟨smallSaddleBox_subset_inverseSaddleDomain hp,mem_univ _⟩,he⟩,hc.1,hc.2.1,?_,?_,hat.le,hxt.le⟩
  · exact hc.1 ▸ hut.le
  · exact hc.2.1 ▸ hvt.le

/-- All dynamic premises refer strictly to earlier times. -/
theorem from_left {T:ℝ} (h3:3≤q) (hC:C.positive) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (m:Fin 2) (n:ℕ) (ht:T∈Ioc (0:ℝ) 1)
    (before:∀t∈Ico (0:ℝ) T,InChart C h m n t ∧ Bounds C h m n t):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,InChart C h m n t:=by
  let γ:=axes q L n (tags h m)
  have box:γ T∈sourceBox:=(SourceQuietChartClosure.at_contact ht.1 ht.2 γ (axes_continuous h h3 m n)
    (fun t hb=>BootstrapChartMaterial.source_box_of_chart hu hd (before t hb).1)).1
  have hcl:T∈closure (Ico (0:ℝ) T):=by rw [closure_Ico ht.1.ne];exact ⟨ht.1.le,le_rfl⟩
  have sub:Ico (0:ℝ) T⊆Icc (0:ℝ) 1:=fun t hb=>⟨hb.1,hb.2.le.trans ht.2⟩
  have pass (f:ℝ→ℝ) (c:ℝ) (hc:ContinuousOn f (Icc (0:ℝ) 1)) (b:∀t∈Ico (0:ℝ) T,f t≤c):f T≤c:=
    ContinuousWithinAt.closure_le hcl ((hc T ⟨ht.1.le,ht.2⟩).mono sub) continuousWithinAt_const b
  obtain ⟨cu,cv,ca,cx⟩:=monitors h h3 m n
  exact near h3 hC hu hd m n ⟨ht.1.le,ht.2⟩ box ⟨pass _ _ cu (fun t hb=>(before t hb).2.1),
    pass _ _ cv (fun t hb=>(before t hb).2.2.1),pass _ _ ca (fun t hb=>(before t hb).2.2.2.1),
    pass _ _ cx (fun t hb=>(before t hb).2.2.2.2)⟩

end EulerLean.Patch.BootstrapChartInteriorContact
