import EulerLean.Patch.SourceNativeCompanionMaterial
import EulerLean.Patch.SourceExteriorSourceNorms

/-! Genuine native center/frozen paths and post-entry companion C1. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativeCompanionNorms
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- All actual tag fields are jointly C0; initial transported data prove it. -/
private theorem tag_field_continuous {q L:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (k:ℕ) (l:Fin 4):
    ContinuousOn (fun p:ℝ×Plane=>canonicalVelocity (canonicalTags h 1 k l p.1) p.2)
      (Icc (0:ℝ) 1×ˢ univ):=by
  have hu:=on_unit h h3 1
  have hh:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) (by norm_num:(0:ℝ)≤1)
    (fun _=>1) (μ:=fun _=>canonicalTags h 1 k l) (μ₀:=fun _=>initial h 1 k l) hu.1
    (fun _=>(hu.2.2 k l).1) (fun _=>(disk_properties h 1 k l).1 1) (fun _=>(disk_properties h 1 k l).1 ⊤)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>canonicalTags h 1 k l)=canonicalTags h 1 k l:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hh
  exact hh.1

private theorem frozen_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q)
    {I:Set ℝ} (hI:I⊆Icc (0:ℝ) 1) (b:Fin 4→ℝ→Plane) (hb:∀l,ContinuousOn (b l) I)
    (n:ℕ) (p i:Fin 2) (hgap:∀t∈I,∀l∈(pair p).erase (tag p i),b (tag p i) t-b l t≠0):
    ContinuousOn (fun t=>FrozenComponentVelocity.physical q L N n strength
      (fun k l=>canonicalTags h 1 k l t) (fun l=>b l t) (pair p) (tag p i)) I:=by
  have hPath:ContinuousOn (fun t:ℝ=>(t,b (tag p i) t)) I:=continuousOn_id.prodMk (hb (tag p i))
  have hPatch (k:ℕ) (l:Fin 4):ContinuousOn (fun t=>canonicalVelocity (canonicalTags h 1 k l t) (b (tag p i) t)) I:=by
    exact ContinuousOn.comp (g:=fun z:ℝ×Plane=>canonicalVelocity (canonicalTags h 1 k l z.1) z.2)
      (f:=fun t:ℝ=>(t,b (tag p i) t)) (tag_field_continuous h h3 k l) hPath (fun t ht=>⟨hI ht,mem_univ _⟩)
  have hPoint (l:Fin 4) (hl:l∈(pair p).erase (tag p i)):
      ContinuousOn (fun t=>kernel (b (tag p i) t-b l t)) I:=fun t ht=>
    (KernelGradient.hasFDerivAt_kernel (hgap t ht l hl)).continuousAt.comp_continuousWithinAt
      (f:=fun s:ℝ=>b (tag p i) s-b l s) ((hb (tag p i)).sub (hb l) t ht)
  unfold FrozenComponentVelocity.physical FrozenComponentVelocity.internal HierarchyExteriorFiniteGradient.field
  exact ((continuousOn_finsetSum _ (fun l hl=>(hPoint l hl).const_smul (Scales.Gamma q L n*strength l))).add
    (continuousOn_finsetSum _ (fun l _=>(hPatch n l).const_smul (Scales.Gamma q L n*strength l)))).add
    (continuousOn_finsetSum _ (fun k _=>continuousOn_finsetSum _ (fun l _=>(hPatch k l).const_smul (Scales.Gamma q L k*strength l))))


/-- The full frozen curve retains every actual complementary and remote field. -/
theorem local_data {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) (p:Fin 2):
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t) (fun l=>b4 l t) (pair p) (tag p i)
    let G:=CanonicalPairCompanionMaterialC1.gradient (Scales.Gamma q L n) strength (μ n) (pair p)
    ∃D,IsOpen D ∧ ContDiffOn ℝ 1 G D ∧
      (∀j,ContinuousOn (b j) (Ioo sout H)) ∧ (∀i,ContinuousOn (v i) (Ioo sout H)) ∧
      ∀t∈Ioo sout H,∀j x,x∈Metric.closedBall (b j t) (Scales.d q L n/4)→(t,x)∈D:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let b4:=fun l t=>centroid (μ n l) t
  have hd:0<d:=Scales.d_pos q L n
  have hu:=on_unit h h3 1
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have hTime {t:ℝ} (ht:t∈Icc sout H):t∈Icc (0:ℝ) 1:=⟨he.1.trans ht.1,ht.2.trans hg.1.2⟩
  have hb (t:ℝ) (ht:t∈Icc sout H) (l:Fin 4):b4 l t=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t (hTime ht)).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hCent (l:Fin 4):=CanonicalCentroidC1.centroid_c1 (by norm_num:(0:ℝ)<1) hu.1 hu.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (hu.2.2 n l).1 (memLp_one_iff_integrable.mp ((disk_properties h 1 n l).1 1))
    (disk_properties h 1 n l).2.2.2 (hu.2.2 n l).2.1
  have hbc (l:Fin 4):ContinuousOn (b4 l) (Ioo sout H):=
    ((hCent l).2.1.continuousOn.mono Icc_subset_uIcc).mono (fun t ht=>hTime (Ioo_subset_Icc_self ht))
  have hGeom (t:ℝ) (ht:t∈Icc sout H):PairGeometryData C h n sout t:=
    pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn ⟨he.1.trans ht.1,ht.2⟩ ht.1 hout
  have hCar (t:ℝ) (ht:t∈Icc sout H) (l:Fin 4):∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (b4 l t) (d/4)→μ n l t y=0:=by
    rw [hb t ht l]
    apply vanishes_off h3 1 n l (hTime ht)
    apply ((hGeom t ht).core l).trans
    apply Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall _)
    have hh:=(hGeom t ht).receiving
    have hh0:=mul_pos (hGeom t ht).radius_pos hd
    linarith only [hh,hh0]
  have hSep (t:ℝ) (ht:t∈Icc sout H) (j:Fin 4) (hj:j∈pair p) (l:Fin 4) (hl:l∈Finset.univ\pair p):
      2*d≤‖b4 j t-b4 l t‖:=by
    rw [hb t ht j,hb t ht l]
    have hh:=SourceCompanionQueryGeometry.cross_gap _ (hGeom t ht).first.2 (hGeom t ht).second.2 le_rfl p hj hl
    linarith only [hh,(hGeom t ht).separation]
  have hC1:=SourcePostEntryCompanionC1.properties he.1 (sub_nonneg.mpr he.2)
    (by simpa only [add_sub_cancel] using hg.1.2) (by linarith only [hd]:d/3+d/4<2*d)
    hu.1 hu.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (Scales.Gamma q L n) strength (pair p) (μ n) (initial h 1 n) (fun l=>(hu.2.2 n l).1)
    (fun l=>(disk_properties h 1 n l).1 1) (fun l=>(disk_properties h 1 n l).1 ⊤)
    (fun l=>(hu.2.2 n l).2.1)
    (fun t ht l=>hCar t (by simpa only [add_sub_cancel] using ht) l)
    (fun t ht j hj l hl=>hSep t (by simpa only [add_sub_cancel] using ht) j hj l hl)
  refine ⟨SourcePostEntryCompanionC1.domain sout (H-sout) (d/3) (μ n) (pair p),hC1.1,hC1.2.1,
    fun j=>hbc _,?_,?_⟩
  · intro i
    apply frozen_continuous h h3 (fun t ht=>hTime (Ioo_subset_Icc_self ht)) b4 hbc n p i
    intro t ht l hl
    have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 ⟨he.1.trans ht.1.le,ht.2.le⟩).2
    have hh:=hGeo.separation n hn (tag p i) l (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1,Finset.mem_univ _⟩)
    have hStage:BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,sout,ht.1.le,hout⟩
    simp only [Lemma42StageGeometry.allowance,if_pos hStage] at hh
    change (3/4:ℝ)*d≤‖b4 (tag p i) t-b4 l t‖ at hh
    exact norm_pos_iff.mp ((mul_pos (by norm_num:(0:ℝ)<3/4) hd).trans_le hh)
  · intro t ht j x hx
    refine ⟨by simpa only [add_sub_cancel] using ht,tag p j,?_,?_⟩
    · fin_cases p <;> fin_cases j <;> decide
    · apply Metric.mem_ball.mpr
      have hh:=Metric.mem_closedBall.mp hx
      linarith only [hh,hd]

end EulerLean.Patch.SourceNativeCompanionNorms
