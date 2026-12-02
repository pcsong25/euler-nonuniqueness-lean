import EulerLean.Patch.SourceNativePairSpatialNorms
import EulerLean.Patch.BootstrapNativePairHistory
import EulerLean.Patch.ReferenceHierarchyFrozenMaterialBoundC1

/-! Actual whole-cluster material remainder on native outgoing tubes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairMaterialBounds
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- Original physical transport and all-stage clearance give genuine joint
C1 of the remote gradient on a neighborhood of each closed receiving tube,
and its material estimate in BOTH independently frozen pair velocities. -/
theorem remote_data {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H) (hH:0<H)
    (hcs:C.cstar=1/8) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
    let G:=fun z:ℝ×Plane=>fderiv ℝ (V z.1) z.2
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
      (fun l=>b4 l t) (pair p) (tag p i)
    ∃D,IsOpen D ∧ ContDiffOn ℝ 1 G D ∧
      (∀t∈Ioo sout H,∀j:Fin 2,∀x∈Metric.closedBall (b4 (tag p j) t) (Scales.d q L n/4),(t,x)∈D) ∧
      ∀t∈Ioo sout H,∀i j:Fin 2,∀x∈Metric.closedBall (b4 (tag p j) t) (Scales.d q L n/4),
        ‖fderiv ℝ G (t,x) (1,v i t)‖≤2097152*Scales.h L^(2*Scales.beta q-1):=by
  have h3:=hreg.1
  have hGeom:=BootstrapNativePairHistory.geometry hreg hcs hδ hcone hH le_rfl
  have htr:=BootstrapNativePairHistory.transport hreg hH.le le_rfl
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let Ω:=(h.evolution 1).vorticity
  let Ω0:=SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)
  let b4:=fun l t=>centroid (μ n l) t
  let d:=Scales.d q L n
  let Z:=TransportedCanonicalReference.reference H Ω
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let G:=fun z:ℝ×Plane=>fderiv ℝ (V z.1) z.2
  have hd:0<d:=Scales.d_pos q L n
  have hΩ1:MemLp Ω0 1 volume:=OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  have hΩTop:MemLp Ω0 ⊤ volume:=OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  have hZ:ContinuousOn Z (Icc (0:ℝ) H):=
    (TransportedCanonicalReference.bounds
      (M:=(eLpNorm Ω0 1 volume).toReal+(eLpNorm Ω0 (ENNReal.ofReal q) volume).toReal)
      hH (by linarith only [h3]) htr.1 htr.2.1 hΩ1 hΩTop le_rfl).1.continuous.continuousOn
  have hC (t:ℝ) (ht:t∈Icc (0:ℝ) H) (l:Fin 4):
      b4 l t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (C.δloc*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (htr.1.inverse_at t ht)
      ((htr.2.2 n l).1 t ht) (memLp_one_iff_integrable.mp ((disk_properties h 1 n l).1 1))
      (Eventually.of_forall (disk_properties h 1 n l).2.1)
    have h1:=Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at htr.1 (htr.2.2 n l).1
      ((disk_properties h 1 n l).1 1) t ht
    have hTop:=Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at htr.1 (htr.2.2 n l).1
      ((disk_properties h 1 n l).1 ⊤) t ht
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall h1.1 hTop.1 hp.2.1
      (hp.2.2.trans (disk_properties h 1 n l).2.2.1)
      (mul_nonneg hg.2.1.1.le (Scales.R_pos L n).le) ((hGeom t ht n hn).1 l)).2.2
  have hQual (j:Fin 2):=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hH hL hg.2.1.1.le hg.2.1.2.1.le
    (by linarith only [hd]:0<d/2) q N n hn (tag p j) strength hMargin hZ htr.1 htr.2.1 hΩ1 hΩTop
    μ (initial h 1) (fun k _ l=>(htr.2.2 k l).1)
    (fun k _ l=>(disk_properties h 1 k l).1 1) (fun k _ l=>(disk_properties h 1 k l).1 ⊤)
    (fun k _ l=>(disk_properties h 1 k l).2.2.2) (fun k _ l=>(htr.2.2 k l).2)
    (fun t ht=>hC t ht (tag p j)) (fun t ht k hk l=>(hGeom t ht k hk).1 l)
  let D:=⋃j:Fin 2,PhysicalMovingBallGradientC1.domain H (d/2) (b4 (tag p j))
  have hD:IsOpen D:=isOpen_iUnion (fun j=>(hQual j).2.1)
  have hG:ContDiffOn ℝ 1 G D:=ContDiffOn.iUnion_of_isOpen
    (fun j=>(hQual j).2.2.2.1) (fun j=>(hQual j).2.1)
  have he:=BootstrapOutgoingPairGeometry.entry_mem ⟨h3,hv,turn,hm,hg,hcmp⟩ hn hout
  have hInput:=ReferenceHierarchyFrozenMaterialBoundC1.material_bound hH h3 hL hScale hg.2.1.1.le hg.2.1.2.1.le
    (by norm_num:(0:ℝ)<1/16) (by norm_num:(1/16:ℝ)≤1) (by linarith only [hd]:0<d/2) hn hMargin
    strength (fun l=>by fin_cases l <;> norm_num [strength]) (pair p) hZ htr.1 htr.2.1 hΩ1 hΩTop
    μ (initial h 1) (fun k _ l=>(htr.2.2 k l).1)
    (Eventually.of_forall (fun x=>congrFun (initial_partition h 1) x))
    (fun k _ l=>(disk_properties h 1 k l).1 1) (fun k _ l=>(disk_properties h 1 k l).1 ⊤)
    (fun k _ l=>Eventually.of_forall (disk_properties h 1 k l).2.1)
    (fun k _ l=>(disk_properties h 1 k l).2.2.1) (fun k _ l=>(disk_properties h 1 k l).2.2.2)
    (fun k _ l=>(htr.2.2 k l).2) (fun t ht k hk l=>(hGeom t ht k hk).1 l)
    (by
      intro t ht i hi j hj
      have hj':j≠i:=(Finset.mem_erase.mp hj).1
      have hh:=(hGeom t (Ioo_subset_Icc_self ht) n hn).2.1 i j hj'.symm
      have hdn:=Scales.d_pos q L n
      change (1/16:ℝ)*Scales.d q L n≤‖centroid (μ n i) t-centroid (μ n j) t‖
      linarith only [hh,hdn])
    (by
      intro t ht i hi j hj
      exact (hGeom t (Ioo_subset_Icc_self ht) n hn).2.2.2.1 i j (by
        intro heq
        subst j
        exact (Finset.mem_sdiff.mp hj).2 hi))
    (by
      intro t ht k hk l
      exact (hGeom t (Ioo_subset_Icc_self ht) k
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2))).2.2.2.2 l)
  refine ⟨D,hD,hG,?_,?_⟩
  · intro t ht j x hx
    apply mem_iUnion.mpr
    refine ⟨j,⟨⟨he.1.trans_lt ht.1,ht.2⟩,Metric.mem_ball.mpr ?_⟩⟩
    exact (Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hd])
  · intro t ht i j x hx
    have hh:=hInput t ⟨he.1.trans_lt ht.1,ht.2⟩ (tag p i)
      (by fin_cases p <;> fin_cases i <;> decide) (tag p j) x
      (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hd])))
    have hRate:=hh.2
    change ‖fderiv ℝ G (t,x) (1,FrozenComponentVelocity.physical q L N n strength
      (fun k l=>μ k l t) (fun l=>b4 l t) (pair p) (tag p i))‖≤
      (131072/(1/16))*Scales.h L^(2*Scales.beta q-1) at hRate
    norm_num only [show (131072/(1/16):ℝ)=2097152 by norm_num] at hRate
    exact hRate


/-- Actual total exterior gradient and both frozen material derivatives
on the SAME post-entry physical tube. Closed small receiving balls sit
inside a true open spacetime neighborhood; no endpoint time jet is used. -/
theorem total_data {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H) (hH:0<H)
    (hcs:C.cstar=1/8) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let F:=CanonicalPairExteriorMaterialC1.field Γ strength (μ n) (h.evolution 1).vorticity (pair p)
    let G:=fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
      (fun l=>b4 l t) (pair p) (tag p i)
    let ell:=fun t=>‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
    ∃D,IsOpen D ∧ ContDiffOn ℝ 1 G D ∧
      (∀j,ContinuousOn (b j) (Ioo sout H)) ∧ (∀i,ContinuousOn (v i) (Ioo sout H)) ∧
      (∀t∈Ioo sout H,∀j:Fin 2,∀x∈Metric.closedBall (b j t) (d/8),(t,x)∈D) ∧
      ∀t∈Ioo sout H,∀i j:Fin 2,∀x∈Metric.closedBall (b j t) (d/8),
        ‖G (t,x)‖≤320*Γ*d/(ell t)^3+64*Scales.h L^Scales.beta q ∧
        ‖fderiv ℝ G (t,x) (1,v i t)‖≤
          1536*Γ^2/(ell t)^4+8192*Γ*(Γ/d)/(ell t)^3+16384*Scales.h L^Scales.beta q*Γ/(ell t)^2+
          2097152*Scales.h L^(2*Scales.beta q-1) ∧
        ‖fderiv ℝ (fun y=>G (t,y)) x‖≤3840*Γ*d/(ell t)^4+
          256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let μ:=canonicalTags h 1
  let b4:=fun l t=>centroid (μ n l) t
  let b:=fun j=>b4 (tag p j)
  let F:=CanonicalPairExteriorMaterialC1.field Γ strength (μ n) (h.evolution 1).vorticity (pair p)
  let G:=fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2
  let VR:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let GR:=fun z:ℝ×Plane=>fderiv ℝ (VR z.1) z.2
  let GC:=CanonicalPairCompanionMaterialC1.gradient Γ strength (μ n) (pair p)
  have hd:0<d:=Scales.d_pos q L n
  obtain ⟨DR,hDR,hGR,hRTube,hRBound⟩:=remote_data hreg hH hcs hL hScale hδ hcone hn hout hMargin p
  obtain ⟨DC,hDC,hGC,hbc,hvc,hCTube⟩:=SourceNativeCompanionNorms.local_data hreg hδ hcone hn hout p
  let E:=⋃j:Fin 2,(Ioo sout H×ˢ(univ:Set Plane)) ∩
    (fun z:ℝ×Plane=>z.2-b j z.1) ⁻¹' Metric.ball (0:Plane) (d/4)
  have hE:IsOpen E:=by
    apply isOpen_iUnion
    intro j
    have hc:ContinuousOn (fun z:ℝ×Plane=>z.2-b j z.1) (Ioo sout H×ˢ(univ:Set Plane)):=
      continuousOn_snd.sub ((hbc j).comp continuousOn_fst (fun _ hz=>hz.1))
    exact hc.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) Metric.isOpen_ball
  let D:=DR∩DC∩E
  have hD:IsOpen D:=(hDR.inter hDC).inter hE
  have hDSub (z:ℝ×Plane) (hz:z∈D):z∈DR ∧ z∈DC ∧ z∈E:=⟨hz.1.1,hz.1.2,hz.2⟩
  have hEq (z:ℝ×Plane) (hz:z∈D):G z=GR z+GC z:=by
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hDSub z hz).2.2
    have htime:z.1∈Ioo sout H:=hj.1.1
    have hx:z.2∈Metric.closedBall (b j z.1) (d/4):=by
      apply Metric.ball_subset_closedBall
      simpa only [Metric.mem_ball,dist_eq_norm,sub_zero,mem_preimage] using hj.2
    have hAll:=SourceNativePairExterior.at_time hreg hL hScale hδ hcone hn hout
      (Ioo_subset_Icc_self htime) hMargin p j z.2 hx
    have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
    have htH:z.1∈Icc (0:ℝ) H:=⟨he.1.trans htime.1.le,htime.2.le⟩
    have ht1:z.1∈Icc (0:ℝ) 1:=⟨htH.1,htH.2.trans hreg.2.2.choose_spec.2.1.1.2⟩
    have hu:=on_unit h hreg.1 1
    have hb:centroid (μ n (tag p j)) z.1=BootstrapFinitePair.centers h 1 n z.1 (tag p j):=
      integral_congr_ae (((hu.2.2 n (tag p j)).2.2 z.1 ht1).mono fun y hy=>congrArg (fun w:ℝ=>w • y) hy)
    have hxStored:z.2∈Metric.closedBall (BootstrapFinitePair.centers h 1 n z.1 (tag p j)) (d/4):=by
      change z.2∈Metric.closedBall (centroid (μ n (tag p j)) z.1) _ at hx
      rwa [hb] at hx
    let VC:=CanonicalPairCompanionMaterialC1.field Γ strength (μ n) (pair p) z.1
    have hC:DifferentiableAt ℝ VC z.2:=
      (SourceCanonicalCompanionSharp.on_regime hreg hδ hcone hn htH htime.1.le hout p j z.2 hxStored).1.differentiableAt
    have hVR:VR z.1=fun x=>F z.1 x-VC x:=by
      funext x
      have hh:F z.1 x=VR z.1 x+VC x:=hAll.1 x
      rw [hh,add_sub_cancel_right]
    have hR:DifferentiableAt ℝ (VR z.1) z.2:=by
      rw [hVR]
      exact (hAll.2.1.differentiableAt (by simp)).sub hC
    have hF:F z.1=fun x=>VR z.1 x+VC x:=funext hAll.1
    change fderiv ℝ (F z.1) z.2=fderiv ℝ (VR z.1) z.2+fderiv ℝ VC z.2
    rw [hF]
    exact (hR.hasFDerivAt.fun_add hC.hasFDerivAt).fderiv
  have hG:ContDiffOn ℝ 1 G D:=
    ((hGR.mono (fun _ hz=>(hDSub _ hz).1)).add (hGC.mono (fun _ hz=>(hDSub _ hz).2.1))).congr
      (fun z hz=>hEq z hz)
  refine ⟨D,hD,hG,hbc,hvc,?_,?_⟩
  · intro t ht j x hx
    have hxWide:x∈Metric.closedBall (b j t) (d/4):=
      Metric.closedBall_subset_closedBall (by linarith only [hd]) hx
    refine ⟨⟨hRTube t ht j x hxWide,hCTube t ht j x hxWide⟩,mem_iUnion.mpr ⟨j,⟨⟨ht,mem_univ x⟩,?_⟩⟩⟩
    simpa only [mem_preimage,Metric.mem_ball,dist_eq_norm,sub_zero] using
      (Metric.mem_closedBall.mp hx).trans_lt (show d/8<d/4 by linarith only [hd])
  · intro t ht i j x hx
    have hxWide:x∈Metric.closedBall (b j t) (d/4):=
      Metric.closedBall_subset_closedBall (by linarith only [hd]) hx
    have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
    have htH:t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,ht.2.le⟩
    have ht1:t∈Icc (0:ℝ) 1:=⟨htH.1,htH.2.trans hreg.2.2.choose_spec.2.1.1.2⟩
    have hu:=on_unit h hreg.1 1
    have hb:centroid (μ n (tag p j)) t=BootstrapFinitePair.centers h 1 n t (tag p j):=
      integral_congr_ae (((hu.2.2 n (tag p j)).2.2 t ht1).mono fun y hy=>congrArg (fun w:ℝ=>w • y) hy)
    have hxStored:x∈Metric.closedBall (BootstrapFinitePair.centers h 1 n t (tag p j)) (d/4):=by
      change x∈Metric.closedBall (centroid (μ n (tag p j)) t) _ at hxWide
      rwa [hb] at hxWide
    have hz:(t,x)∈D:=by
      refine ⟨⟨hRTube t ht j x hxWide,hCTube t ht j x hxWide⟩,mem_iUnion.mpr ⟨j,⟨⟨ht,mem_univ x⟩,?_⟩⟩⟩
      simpa only [mem_preimage,Metric.mem_ball,dist_eq_norm,sub_zero] using
        (Metric.mem_closedBall.mp hx).trans_lt (show d/8<d/4 by linarith only [hd])
    have hDer: fderiv ℝ G (t,x)=fderiv ℝ GR (t,x)+fderiv ℝ GC (t,x):=by
      have hR:=((hGR.contDiffAt (hDR.mem_nhds (hDSub _ hz).1)).differentiableAt (by norm_num)).hasFDerivAt
      have hC:=((hGC.contDiffAt (hDC.mem_nhds (hDSub _ hz).2.1)).differentiableAt (by norm_num)).hasFDerivAt
      exact ((hR.fun_add hC).congr_of_eventuallyEq (by
        filter_upwards [hD.mem_nhds hz] with z hz
        exact hEq z hz)).fderiv
    refine ⟨(SourceNativePairExterior.at_time hreg hL hScale hδ hcone hn hout
      (Ioo_subset_Icc_self ht) hMargin p j x hxWide).2.2.2.2,?_,
      SourceNativePairSpatialNorms.at_time hreg hL hScale hδ hcone hn hout (Ioo_subset_Icc_self ht) hMargin p j x hxWide⟩
    rw [hDer,add_apply]
    have hR:=hRBound t ht i j x hxWide
    have hC:=(SourceNativeCompanionMaterial.at_time hreg hL hScale hδ hcone hn ht hout p i j x hxStored).2.2
    exact (norm_add_le _ _).trans ((add_le_add hR hC).trans_eq (add_comm _ _))

/-- Original canonical transport supplies joint velocity continuity;
no outgoing regularity or exterior modulus is assumed. -/
private theorem field_continuous {q L:ℝ} {N:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (n:ℕ) (p:Fin 2):
    ContinuousOn (Function.uncurry (CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n)
      strength (canonicalTags h 1 n) (h.evolution 1).vorticity (pair p)))
      (Icc (0:ℝ) 1×ˢ(univ:Set Plane)):=by
  have hu:=on_unit h h3 1
  have hTotal:=(TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) (by norm_num:(0:ℝ)≤1)
    (fun _=>(1:ℝ)) (μ:=fun _=>(h.evolution 1).vorticity)
    (μ₀:=fun _=>SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)) hu.1
    (fun _=>hu.2.1) (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)).1
  have hOne:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ))
      (fun _=>(h.evolution 1).vorticity)=(h.evolution 1).vorticity:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hOne] at hTotal
  have hPair:=(TransportedClusterCanonicalRegularity.source_field_inputs (by norm_num:(0:ℝ)≤1)
    (fun i:pair p=>Scales.Gamma q L n*strength i) (μ:=fun i:pair p=>canonicalTags h 1 n i)
    (μ₀:=fun i:pair p=>initial h 1 n i) hu.1 (fun i=>(hu.2.2 n i).1)
    (fun i=>(disk_properties h 1 n i).1 1) (fun i=>(disk_properties h 1 n i).1 ⊤)).1
  have hEq:ClusterVarianceDynamics.clusterVorticity (fun i:pair p=>Scales.Gamma q L n*strength i)
      (fun i:pair p=>canonicalTags h 1 n i)=
      fun t y=>∑i∈pair p,(Scales.Gamma q L n*strength i)*canonicalTags h 1 n i t y:=by
    funext t y
    exact Finset.sum_coe_sort (pair p) (fun i:Fin 4=>(Scales.Gamma q L n*strength i)*canonicalTags h 1 n i t y)
  rw [hEq] at hPair
  exact hTotal.sub hPair

/-- The actual full cross quotient is continuous on the open physical
outgoing interval. Its denominator is the true nonzero pair length. -/
theorem cross_continuous {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) (p:Fin 2):
    let μ:=canonicalTags h 1
    let b:=fun j t=>centroid (μ n (tag p j)) t
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
    ContinuousOn (NeutralPairSourceNorms.crossRatio b F) (Ioo sout H):=by
  let μ:=canonicalTags h 1
  let b:=fun j t=>centroid (μ n (tag p j)) t
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
  obtain ⟨D,hD,hG,hbc,hvc,hTube⟩:=SourceNativeCompanionNorms.local_data hreg hδ hcone hn hout p
  have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
  have ht1 {t:ℝ} (ht:t∈Ioo sout H):t∈Icc (0:ℝ) 1:=
    ⟨he.1.trans ht.1.le,ht.2.le.trans hreg.2.2.choose_spec.2.1.1.2⟩
  have hEval (j:Fin 2):ContinuousOn (fun t=>F t (b j t)) (Ioo sout H):=
    (field_continuous h hreg.1 n p).comp (continuousOn_id.prodMk (hbc j)) (fun t ht=>⟨ht1 ht,mem_univ _⟩)
  have hDen:ContinuousOn (fun t=>‖b 0 t-b 1 t‖) (Ioo sout H):=((hbc 0).sub (hbc 1)).norm
  change ContinuousOn (NeutralPairSourceNorms.crossRatio b F) (Ioo sout H)
  intro t ht
  have hh:=pair_geometry hreg hδ hcone hn ⟨he.1.trans ht.1.le,ht.2.le⟩ ht.1.le hout
  have hu:=on_unit h hreg.1 1
  have hb (i:Fin 4):centroid (μ n i) t=BootstrapFinitePair.centers h 1 n t i:=
    integral_congr_ae (((hu.2.2 n i).2.2 t (ht1 ht)).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hlen:(3/4:ℝ)*Scales.d q L n≤‖b 0 t-b 1 t‖:=by
    simp only [b,hb]
    fin_cases p
    · exact hh.first.1
    · exact hh.second.1
  exact ((((hEval 0).sub (hEval 1)).norm) t ht).div (hDen t ht)
    (ne_of_gt ((mul_pos (by norm_num:(0:ℝ)<3/4) (Scales.d_pos q L n)).trans_le hlen))

end EulerLean.Patch.SourceNativePairMaterialBounds
