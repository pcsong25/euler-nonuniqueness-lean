import EulerLean.Patch.SourceNativeCompanionCosts
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.BootstrapOutgoingPairGeometry

/-! The actual total-minus-pair exterior on native receiving balls. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairExterior
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open Euler.PlanarDivCurl Euler.PlanarConvection
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

private theorem finite_offsource {a:ℝ} (ha:0<a) (I:Finset (Fin 4))
    (w:Fin 4→ℝ) (ρ:Fin 4→Plane→ℝ) (hρ:∀i∈I,Integrable (ρ i) volume)
    (x:Plane) (hgap:∀i∈I,∀ᵐy∂(volume:Measure Plane),ρ i y≠0→a≤‖x-y‖):
    let F:=fun z=>∑i∈I,w i • canonicalVelocity (ρ i) z
    DifferentiableAt ℝ F x ∧ divergenceMap (fderiv ℝ F x)=0 ∧ curlMap (fderiv ℝ F x)=0:=by
  have hD (i:Fin 4) (hi:i∈I):
      HasFDerivAt (canonicalVelocity (ρ i)) (fderiv ℝ (canonicalVelocity (ρ i)) x) x ∧
      divergenceMap (fderiv ℝ (canonicalVelocity (ρ i)) x)=0 ∧
      curlMap (fderiv ℝ (canonicalVelocity (ρ i)) x)=0:=by
    have hh:=OffSourceKernelDivCurl.hasFDerivAt_div_curl (hρ i hi) aemeasurable_id ha (hgap i hi)
    simpa only [id_eq] using ⟨hh.2.1.differentiableAt.hasFDerivAt,hh.2.2.1,hh.2.2.2⟩
  have hF:HasFDerivAt (fun z=>∑i∈I,w i • canonicalVelocity (ρ i) z)
      (∑i∈I,w i • fderiv ℝ (canonicalVelocity (ρ i)) x) x:=
    HasFDerivAt.fun_sum (fun i hi=>(hD i hi).1.const_smul (w i))
  refine ⟨hF.differentiableAt,?_,?_⟩
  · rw [hF.fderiv,map_sum]
    exact Finset.sum_eq_zero (fun i hi=>by rw [map_smul,(hD i hi).2.1,smul_zero])
  · rw [hF.fderiv,map_sum]
    exact Finset.sum_eq_zero (fun i hi=>by rw [map_smul,(hD i hi).2.2,smul_zero])

/-- All analytic conclusions concern the actual original canonical field.
The extra scale margin is numerical, and no whole core-ball macro containment
or exterior regularity/cost is supplied as a premise. -/
theorem at_time {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Icc sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n)
    (p j:Fin 2) (x:Plane)
    (hx:x∈Metric.closedBall (centroid (canonicalTags h 1 n (tag p j)) t) (Scales.d q L n/4)):
    let μ:=canonicalTags h 1
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
      (h.evolution 1).vorticity (pair p) t
    let VR:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
    let VC:=CanonicalPairCompanionMaterialC1.field (Scales.Gamma q L n) strength (μ n) (pair p) t
    (∀z:Plane,F z=VR z+VC z) ∧ ContDiffAt ℝ (⊤:ℕ∞) F x ∧
    divergenceMap (fderiv ℝ F x)=0 ∧ curlMap (fderiv ℝ F x)=0 ∧
    ‖fderiv ℝ F x‖≤320*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+64*Scales.h L^Scales.beta q:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let b:=fun i=>centroid (μ n i) t
  let Z:=reference h 1 t+(Scales.R L n:Plane)
  let rad:=C.δloc*Scales.R L n
  let VR:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let VC:=CanonicalPairCompanionMaterialC1.field Γ strength (μ n) (pair p) t
  let F:=CanonicalPairExteriorMaterialC1.field Γ strength (μ n) (h.evolution 1).vorticity (pair p) t
  have hd:0<d:=Scales.d_pos q L n
  have hr:0<rad:=mul_pos hg.2.1.1 (Scales.R_pos L n)
  have he:=BootstrapOutgoingPairGeometry.entry_mem ⟨h3,hv,turn,hm,hg,hcmp⟩ hn hout
  have htH:t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1,ht.2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨htH.1,htH.2.trans hg.1.2⟩
  have hu:=on_unit h h3 1
  have hp (k:ℕ) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hu.1.inverse_at t ht1) ((hu.2.2 k l).1 t ht1)
    (memLp_one_iff_integrable.mp ((disk_properties h 1 k l).1 1)) (Eventually.of_forall (disk_properties h 1 k l).2.1)
  have hTop (k:ℕ) (l:Fin 4):MemLp (μ k l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hu.1 (hu.2.2 k l).1 ((disk_properties h 1 k l).1 ⊤) t ht1).1
  have hMass (k:ℕ) (l:Fin 4):(∫y,μ k l t y)=1:=(hp k l).2.2.trans (disk_properties h 1 k l).2.2.1
  have hb (l:Fin 4):b l=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t ht1).mono fun y hy=>congrArg (fun w:ℝ=>w • y) hy)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1 hout
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 htH).2
  have hCar (l:Fin 4):∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (b l) (d/4)→μ n l t y=0:=by
    rw [hb]
    apply vanishes_off h3 1 n l ht1
    apply (hGeom.core l).trans
    apply Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall _)
    linarith only [hGeom.receiving,mul_nonneg hGeom.radius_pos.le hd.le]
  have hSep (l:Fin 4) (hl:l∈Finset.univ\pair p):2*d≤‖b (tag p j)-b l‖:=by
    rw [hb,hb]
    have hh:=SourceCompanionQueryGeometry.cross_gap _ hGeom.first.2 hGeom.second.2 le_rfl p
      (show tag p j∈pair p by fin_cases p <;> fin_cases j <;> decide) hl
    linarith only [hh,hGeom.separation]
  have hGap (z:Plane) (hz:z∈Metric.ball (b (tag p j)) (d/3)) (l:Fin 4) (hl:l∈Finset.univ\pair p):
      ∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→d≤‖z-y‖:=by
    filter_upwards [hCar l] with y hy hnz
    have hys:y∈Metric.closedBall (b l) (d/4):=by_contra fun ho=>hnz (hy ho)
    have htri:=dist_triangle4 (b (tag p j)) z y (b l)
    have hzs:=Metric.mem_ball.mp hz
    have hys':=Metric.mem_closedBall.mp hys
    rw [dist_comm (b (tag p j)) z] at htri
    simp only [dist_eq_norm] at htri hzs hys'
    linarith only [htri,hzs,hys',hSep l hl,hd]
  have hComp (z:Plane) (hz:z∈Metric.ball (b (tag p j)) (d/3)):
      DifferentiableAt ℝ VC z ∧ divergenceMap (fderiv ℝ VC z)=0 ∧ curlMap (fderiv ℝ VC z)=0:=
    finite_offsource hd (Finset.univ\pair p) (fun l=>Γ*strength l) (fun l=>μ n l t)
      (fun l _=>(hp n l).1) z (hGap z hz)
  have hCompSmooth:ContDiffOn ℝ (⊤:ℕ∞) VC (Metric.ball (b (tag p j)) (d/3)):=by
    have hA:=ExteriorComplexAnalytic.analyticOnNhd_conjugate Metric.isOpen_ball
      (fun z hz=>(hComp z hz).1.differentiableWithinAt) (fun z hz=>(hComp z hz).2.1) (fun z hz=>(hComp z hz).2.2)
    intro z hz
    have hs:ContDiffAt ℝ (⊤:ℕ∞) (fun y:Plane=>star (VC y)) z:=(hA z hz).contDiffAt.restrict_scalars ℝ
    have hh:=Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z hs
    change ContDiffAt ℝ (⊤:ℕ∞) (fun y:Plane=>star (star (VC y))) z at hh
    simpa only [star_star] using hh.contDiffWithinAt
  have hbMacro:b (tag p j)∈Metric.closedBall Z rad:=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (memLp_one_iff_integrable.mpr (hp n _).1) (hTop n _)
      (hp n _).2.1 (hMass n _) hr.le (hGeo.coarse n hn _)).2.2
  have hxComp:x∈Metric.ball (b (tag p j)) (d/3):=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hd]))
  have hxRemote:x∈Metric.ball Z (2*rad):=by
    have hh:=Metric.mem_closedBall.mp hx
    have hm:=Metric.mem_closedBall.mp hbMacro
    have htri:=dist_triangle x (b (tag p j)) Z
    apply Metric.mem_ball.mpr
    dsimp only [rad,d] at *
    linarith only [hh,hm,htri,hMargin,Scales.d_pos q L n]
  have hRem:=HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) (n:=n) hL hg.2.1.1.le hg.2.1.2.1.le
    strength (fun k l=>μ k l t) (reference h 1 t) (fun k _ l=>(hp k l).1) hGeo.coarse
  have hxRemote':x∈Metric.ball (reference h 1 t+(Scales.R L n:Plane)) (2*C.δloc*Scales.R L n):=by
    simpa only [Z,rad,mul_assoc] using hxRemote
  have hSplit (z:Plane):F z=VR z+VC z:=by
    have hInit:SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)=ᵐ[volume]
        HierarchyVelocitySplitting.density q L N strength (initial h 1):=
      Eventually.of_forall (fun y=>congrFun (initial_partition h 1) y)
    have hID:canonicalVelocity ((h.evolution 1).vorticity t) z=
        canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)) z:=
      (TransportedHierarchyIdentification.canonical_at q L N strength hu.1 hu.2.1
        (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
        μ (initial h 1) (fun k _ l=>(hu.2.2 k l).1) hInit (fun k _ l=>(disk_properties h 1 k l).1 1)
        (fun k _ l=>(disk_properties h 1 k l).1 ⊤) t ht1 z).2.2.2.1
    change canonicalVelocity _ z-canonicalVelocity _ z=_
    rw [hID]
    exact (CanonicalPairExteriorMaterialC1.canonical_split q L hn strength (fun k l=>μ k l t) (pair p) z
      (fun k _ l=>memLp_one_iff_integrable.mpr (hp k l).1) (fun k _ l=>hTop k l)).2.2
  have hFeq:F=fun z=>VR z+VC z:=funext hSplit
  have hRAt:ContDiffAt ℝ (⊤:ℕ∞) VR x:=hRem.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxRemote')
  have hCAt:ContDiffAt ℝ (⊤:ℕ∞) VC x:=hCompSmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hxComp)
  have hFD:fderiv ℝ F x=fderiv ℝ VR x+fderiv ℝ VC x:=by
    rw [hFeq]
    exact ((hRAt.differentiableAt (by simp)).hasFDerivAt.fun_add
      (hCAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hGrad:=HierarchyExteriorFiniteGradient.gradient_bound h3 hL hScale hg.2.1.1.le hg.2.1.2.1.le hn
    strength (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
    (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse
    (Metric.ball_subset_closedBall hxRemote')
  have hSp:=SourceCanonicalCompanionSharp.on_regime ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1 hout p j x (by rwa [←hb] )
  dsimp only
  refine ⟨hSplit,?_,?_,?_,?_⟩
  · change ContDiffAt ℝ (⊤:ℕ∞) F x
    rw [hFeq]
    exact hRAt.add hCAt
  · rw [hFD,map_add,(hRem.2 x hxRemote').1,(hComp x hxComp).2.1,zero_add]
  · rw [hFD,map_add,(hRem.2 x hxRemote').2,(hComp x hxComp).2.2,zero_add]
  · rw [hFD]
    exact (norm_add_le _ _).trans ((add_le_add hGrad.2.2 hSp.2.2.2.1).trans_eq (add_comm _ _))

/-- The literal total-exterior gradient norm on the original open receiving
union is genuinely finite before its real value is compared. -/
theorem spatial_norm {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Icc sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let μ:=canonicalTags h 1
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
      (h.evolution 1).vorticity (pair p) t
    let U:=⋃j:Fin 2,Metric.ball (centroid (μ n (tag p j)) t) (Scales.d q L n/4)
    let A:=320*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+64*Scales.h L^Scales.beta q
    MemLp (fderiv ℝ F) ⊤ ((volume:Measure Plane).restrict U) ∧
    eLpNorm (fderiv ℝ F) ⊤ ((volume:Measure Plane).restrict U)≤ENNReal.ofReal A ∧
    eLpNorm (fderiv ℝ F) ⊤ ((volume:Measure Plane).restrict U)<⊤ ∧
    (eLpNorm (fderiv ℝ F) ⊤ ((volume:Measure Plane).restrict U)).toReal≤A:=by
  let μ:=canonicalTags h 1
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
    (h.evolution 1).vorticity (pair p) t
  let U:=⋃j:Fin 2,Metric.ball (centroid (μ n (tag p j)) t) (Scales.d q L n/4)
  let A:=320*Scales.Gamma q L n*Scales.d q L n/
    ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+64*Scales.h L^Scales.beta q
  have hU:IsOpen U:=isOpen_iUnion (fun _=>Metric.isOpen_ball)
  have hAt (x:Plane) (hx:x∈U):ContDiffAt ℝ (⊤:ℕ∞) F x ∧ ‖fderiv ℝ F x‖≤A:=by
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    have hh:=at_time hreg hL hScale hδ hcone hn hout ht hMargin p j x (Metric.ball_subset_closedBall hj)
    exact ⟨hh.2.1,hh.2.2.2.2⟩
  have hC:ContinuousOn (fderiv ℝ F) U:=fun x hx=>
    ((hAt x hx).1.continuousAt_fderiv (by simp)).continuousWithinAt
  have hBound:∀ᵐx∂((volume:Measure Plane).restrict U),‖fderiv ℝ F x‖≤A:=by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (hAt x hx).2
  have hRaw:=eLpNormEssSup_le_of_ae_bound hBound
  rw [←eLpNorm_exponent_top] at hRaw
  have hFin:=hRaw.trans_lt ENNReal.ofReal_lt_top
  have hA:0≤A:=by
    have hΓ:=Scales.Gamma_pos q L n
    have hd:=Scales.d_pos q L n
    have hg:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
    dsimp only [A]
    positivity
  exact ⟨memLp_top_of_bound (hC.aestronglyMeasurable hU.measurableSet) A hBound,hRaw,hFin,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hA)⟩

/-- The only receiving/macro scale margin is uniform before every index
and cutoff, and is the usual original concentric-ball margin. -/
theorem eventually_scale_margin {q δ:ℝ} (h3:3≤q) (hδ:0<δ):
    ∀ᶠL:ℝ in atTop,Real.log 8≤L ∧ ∀n:ℕ,Scales.d q L n/2≤δ*Scales.R L n:=by
  filter_upwards [Scales.eventually_scale_admissible h3,
    Scales.ConcentricMarginParameters.eventually_margin hδ 1] with L hL hm
  refine ⟨hL.1,fun n=>?_⟩
  have hd:=NonselfCentroidBallSpatial.d_le_h_mul_radius h3 (Scales.L_pos_of_log_eight_le hL.1).le n
  have hh:=mul_le_mul_of_nonneg_right (show Scales.h L/2≤δ by simpa only [mul_one] using hm)
    (Scales.R_pos L n).le
  linarith only [hd,hh]

end EulerLean.Patch.SourceNativePairExterior
