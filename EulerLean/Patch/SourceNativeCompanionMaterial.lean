import EulerLean.Patch.SourceCompanionQueryGeometry
import EulerLean.Patch.SourcePostEntryCompanionMaterial

/-! Sharp companion material derivative from the native common stopped pair. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativeCompanionMaterial
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open SourceCanonicalCompanionSharp
open scoped ENNReal Topology

theorem at_time {q L : ℝ} {N : ℕ} {hq : 1<q}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout)
    {n : ℕ} (hn : n≤N) {sout t : ℝ} (ht : t∈Ioo sout H)
    (hout : BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (p i j : Fin 2) (x : Plane)
    (hx : x∈Metric.closedBall (BootstrapFinitePair.centers h 1 n t (tag p j)) (Scales.d q L n/4)) :
    let Γ:=Scales.Gamma q L n
    let d:=Scales.d q L n
    let ell:=‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
    let μ:=canonicalTags h 1
    let b:=fun l=>centroid (μ n l) t
    let v:=FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t) b (pair p) (tag p i)
    (∀l∈Finset.univ\pair p,Integrable (ExteriorMaterialRate.materialDensity
      (fun y=>(Γ*strength l)*μ n l t y) x v (canonicalVelocity ((h.evolution 1).vorticity t))) volume) ∧
    fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ strength (μ n) (pair p)) (t,x) (1,v)=
      CanonicalPairCompanionMaterialC1.materialRate Γ strength (μ n) (h.evolution 1).vorticity (pair p) (t,x) v ∧
    ‖fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ strength (μ n) (pair p)) (t,x) (1,v)‖≤
      1536*Γ^2/ell^4+8192*Γ*(Γ/d)/ell^3+16384*Scales.h L^Scales.beta q*Γ/ell^2 := by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let d:=Scales.d q L n
  let μ:=canonicalTags h 1
  let s:=pairRadius h n sout*d
  let b:=fun u=>BootstrapFinitePair.centers h 1 n u
  have hd : 0<d:=Scales.d_pos q L n
  have he : sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have htH : t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,ht.2.le⟩
  have hTime {u:ℝ} (hu:u∈Icc sout H) : u∈Icc (0:ℝ) H:=⟨he.1.trans hu.1,hu.2⟩
  have hTime1 {u:ℝ} (hu:u∈Icc sout H) : u∈Icc (0:ℝ) 1:=⟨(hTime hu).1,hu.2.trans hg.1.2⟩
  have hUnit:=on_unit h h3 1
  have hb (u:ℝ) (hu:u∈Icc sout H) (l:Fin 4):centroid (μ n l) u=b u l:=
    integral_congr_ae ((((hUnit.2.2 n l).2.2 u (hTime1 hu))).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hGeom (u:ℝ) (hu:u∈Icc sout H):PairGeometryData C h n sout u:=
    pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn (hTime hu) hu.1 hout
  have hsmax : s≤3*d/128:=by
    have hh:=mul_le_mul_of_nonneg_right (hGeom sout ⟨le_rfl,he.2⟩).radius_le hd.le
    exact hh.trans_eq (by ring)
  have hspos : 0<s:=mul_pos (hGeom sout ⟨le_rfl,he.2⟩).radius_pos hd
  have hLocal (u:ℝ) (hu:u∈Icc sout H) (l:Fin 4):∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) u) s→μ n l u y=0:=by
    rw [hb u hu l]
    apply vanishes_off h3 1 n l (hTime1 hu)
    exact ((hGeom u hu).core l).trans Metric.ball_subset_closedBall
  have hSep (u:ℝ) (hu:u∈Icc sout H) (j:Fin 4) (hj:j∈pair p)
      (l:Fin 4) (hl:l∈Finset.univ\pair p):2*d≤‖centroid (μ n j) u-centroid (μ n l) u‖:=by
    rw [hb u hu j,hb u hu l]
    have hG:=hGeom u hu
    have hh:=SourceCompanionQueryGeometry.cross_gap (b u) hG.first.2 hG.second.2 le_rfl p hj hl
    linarith only [hh,hG.separation]
  have hNow:=hGeom t ⟨ht.1.le,ht.2.le⟩
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 htH).2
  have hAllCent (l k:Fin 4) (hk:k≠l) : (3/4:ℝ)*d≤‖b t l-b t k‖:=by
    have hh:=hGeo.separation n hn l k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
    rw [hb t ⟨ht.1.le,ht.2.le⟩ l,hb t ⟨ht.1.le,ht.2.le⟩ k] at hh
    have hStage : BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=
      ⟨rfl,sout,ht.1.le,hout⟩
    simpa only [Lemma42StageGeometry.allowance,if_pos hStage] using hh
  have hGuard:=SourceCompanionQueryGeometry.at_query (fun l=>μ n l t) (b t) hd hNow.separation hspos.le hsmax
    hNow.first.2 hNow.second.2 le_rfl hAllCent
    (fun l=>by simpa only [hb t ⟨ht.1.le,ht.2.le⟩ l] using hLocal t ⟨ht.1.le,ht.2.le⟩ l) p i j x hx
  have hi : tag p i∈pair p:=by fin_cases p <;> fin_cases i <;> decide
  have hδ0 : 0≤C.δloc:=hg.2.1.1.le
  have hδmax : C.δloc≤1/64:=hg.2.1.2.1.le
  have hProb (k:ℕ) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hUnit.1.inverse_at t (hTime1 ⟨ht.1.le,ht.2.le⟩)) ((hUnit.2.2 k l).1 t (hTime1 ⟨ht.1.le,ht.2.le⟩))
    (memLp_one_iff_integrable.mp ((disk_properties h 1 k l).1 1))
    (Eventually.of_forall (disk_properties h 1 k l).2.1)
  have hCurrent1 (k:ℕ) (l:Fin 4):MemLp (μ k l t) 1 volume:=memLp_one_iff_integrable.mpr (hProb k l).1
  have hCurrentTop (k:ℕ) (l:Fin 4):MemLp (μ k l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hUnit.1 ((hUnit.2.2 k l).1)
      ((disk_properties h 1 k l).1 ⊤) t (hTime1 ⟨ht.1.le,ht.2.le⟩)).1
  have hMass (k:ℕ) (l:Fin 4):(∫y:Plane,μ k l t y)=1:=(hProb k l).2.2.trans (disk_properties h 1 k l).2.2.1
  have hCenter:= (SourceProbabilityCentroidBall.centroid_mem_closedBall (hCurrent1 n (tag p i))
    (hCurrentTop n (tag p i)) (hProb n (tag p i)).2.1 (hMass n (tag p i))
    (mul_nonneg hδ0 (Scales.R_pos L n).le) (hGeo.coarse n hn (tag p i))).2.2
  have hDom : (t,x)∈SourcePostEntryCompanionC1.domain sout (H-sout) (d/3) (μ n) (pair p):=by
    refine ⟨by simpa only [add_sub_cancel] using ht,tag p j,?_,?_⟩
    · fin_cases p <;> fin_cases j <;> decide
    · rw [hb t ⟨ht.1.le,ht.2.le⟩ (tag p j)]
      have hh:=Metric.mem_closedBall.mp hx
      apply Metric.mem_ball.mpr
      linarith only [hh,hd]
  have hFieldInit : SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength (initial h 1):=
    Eventually.of_forall (fun x=>congrFun (initial_partition h 1) x)
  have hMain:=SourcePostEntryCompanionMaterial.at_time he.1 (sub_nonneg.mpr he.2) (by simpa only [add_sub_cancel] using hg.1.2)
    h3 hL hScale hδ0 hδmax (by linarith only [hsmax,hd]:d/3+s<2*d)
    (by positivity:0<(3/8:ℝ)*d) (by linarith only [hNow.separation,hd]:0<‖GeneralPairs.q (b t)‖/4)
    hn strength (fun l=>by fin_cases l <;> norm_num [strength]) hUnit.1 hUnit.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    μ (initial h 1) (fun k _ l=>(hUnit.2.2 k l).1) hFieldInit
    (fun k _ l=>(disk_properties h 1 k l).1 1) (fun k _ l=>(disk_properties h 1 k l).1 ⊤)
    (fun k _ l=>Eventually.of_forall (disk_properties h 1 k l).2.1)
    (fun k _ l=>(disk_properties h 1 k l).2.2.1) (fun l=>(hUnit.2.2 n l).2.1) (pair p) (tag p i) hi
    (fun u hu l=>hLocal u (by simpa only [add_sub_cancel] using hu) l)
    (fun u hu l hl k hk=>hSep u (by simpa only [add_sub_cancel] using hu) l hl k hk)
    (t,x) hDom (reference h 1 t) hGeo.coarse
    (Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ0 (Scales.R_pos L n).le]) hCenter)
    (by simpa only [hb t ⟨ht.1.le,ht.2.le⟩] using hGuard.1)
    (by simpa only [hb t ⟨ht.1.le,ht.2.le⟩] using hGuard.2.1)
    (by simpa only [hb t ⟨ht.1.le,ht.2.le⟩] using hGuard.2.2.1)
    hGuard.2.2.2.1 (by simpa only [hb t ⟨ht.1.le,ht.2.le⟩] using hGuard.2.2.2.2)
    (by norm_num:0<(3/4:ℝ)) (by linarith only [hNow.separation,hd]:0<‖GeneralPairs.q (b t)‖)
    (by ring) rfl (by fin_cases p <;> decide)
  dsimp only at hMain ⊢
  refine ⟨hMain.2.1,hMain.2.2.1,?_⟩
  exact hMain.2.2.2.trans_eq (by norm_num [b])

end EulerLean.Patch.SourceNativeCompanionMaterial
