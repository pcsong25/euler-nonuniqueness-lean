import EulerLean.Patch.SourceNativeCompanionCrossCenter
import EulerLean.Patch.SourceNeutralPairVectorC1
import EulerLean.Patch.SourceSharpCompanionCosts
import EulerLean.Foundation.FinitePlaneACIntegralEquation

/-! Both actual physical dipole rates, with the genuine remote average paid. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairVector
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

private theorem remote_average {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Icc (0:ℝ) H) (hst:sout≤t)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) (p:Fin 2):
    let μ:=canonicalTags h 1
    let F:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
    ‖(∫x,μ n (tag p 0) t x • F x)-(∫x,μ n (tag p 1) t x • F x)‖≤160*Scales.h L^Scales.beta q*Scales.d q L n:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let F:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let Z:=reference h 1 t+(Scales.R L n:Plane)
  let rad:=C.δloc*Scales.R L n
  have hd:0<d:=Scales.d_pos q L n
  have hPow:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hδ0:0≤C.δloc:=hg.2.1.1.le
  have hδ64:C.δloc≤1/64:=hg.2.1.2.1.le
  have hrad:0≤rad:=mul_nonneg hδ0 (Scales.R_pos L n).le
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.1.2⟩
  have hu:=on_unit h h3 1
  have hp (k:ℕ) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hu.1.inverse_at t ht1) ((hu.2.2 k l).1 t ht1)
    (memLp_one_iff_integrable.mp ((disk_properties h 1 k l).1 1)) (Eventually.of_forall (disk_properties h 1 k l).2.1)
  have hTop (k:ℕ) (l:Fin 4):MemLp (μ k l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hu.1 (hu.2.2 k l).1 ((disk_properties h 1 k l).1 ⊤) t ht1).1
  have hMass (k:ℕ) (l:Fin 4):(∫x,μ k l t x)=1:=(hp k l).2.2.trans (disk_properties h 1 k l).2.2.1
  have hb (l:Fin 4):centroid (μ n l) t=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t ht1).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn ht hst hout
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 ht).2
  have hCar (i:Fin 2):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ n (tag p i)) t) (d/4)→μ n (tag p i) t x=0:=by
    rw [hb]
    apply vanishes_off h3 1 n _ ht1
    apply (hGeom.core _).trans
    apply Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall _)
    linarith only [hGeom.receiving,mul_nonneg hGeom.radius_pos.le hd.le]
  have hCenter (i:Fin 2):centroid (μ n (tag p i)) t∈Metric.closedBall Z rad:=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (memLp_one_iff_integrable.mpr (hp n _).1) (hTop n _)
      (hp n _).2.1 (hMass n _) hrad (hGeo.coarse n hn _)).2.2
  have hF:Continuous F:=by
    unfold F HierarchyExteriorFiniteGradient.field
    apply continuous_finsetSum
    intro k hk
    apply continuous_finsetSum
    intro l _
    exact (continuous_canonicalVelocity_of_memLp_one_top (memLp_one_iff_integrable.mpr (hp k l).1) (hTop k l)).const_smul (Scales.Gamma q L k*strength l)
  have hGrad (x:Plane) (hx:x∈Metric.closedBall Z (2*rad)):=
    HierarchyExteriorFiniteGradient.gradient_bound h3 hL hScale hδ0 hδ64 hn strength
      (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
      (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse
      (by simpa only [Z,rad,mul_assoc] using hx)
  have hAvg:=SourceSharpCompanionCrossCenter.average_difference (fun i=>μ n (tag p i) t) F
    (r:=d/4) (A:=64*Scales.h L^Scales.beta q) (by positivity)
    (fun i=>(hp n _).1) (fun i=>hTop n _) (fun i=>(hp n _).2.1) (fun i=>hMass n _)
    hCar (fun i=>hF.continuousOn) (convex_closedBall Z (2*rad))
    (fun i=>Metric.closedBall_subset_closedBall (by linarith only [hrad]) (hCenter i)) (by
      intro i
      filter_upwards [hGeo.coarse n hn (tag p i)] with x hx hnz
      have hin:x∈Metric.closedBall Z rad:=by_contra fun ho=>hnz (hx ho)
      exact Metric.closedBall_subset_closedBall (by linarith only [hrad]) hin)
    (fun x hx=>(hGrad x hx).2.1.differentiableAt) (fun x hx=>(hGrad x hx).2.2)
  have hLen:‖centroid (μ n (tag p 0)) t-centroid (μ n (tag p 1)) t‖≤2*d:=by
    rw [hb,hb]
    fin_cases p
    · exact hGeom.first.2
    · exact hGeom.second.2
  have hL':‖centroid (μ n (tag p 0)) t-centroid (μ n (tag p 1)) t‖+2*(d/4)≤2*d+2*(d/4):=by linarith only [hLen]
  calc
    _≤64*Scales.h L^Scales.beta q*(2*d+2*(d/4)):=
      hAvg.2.trans (mul_le_mul_of_nonneg_left hL' (by positivity))
    _= _:=by dsimp only [d];ring


/-- Actual original-clock derivatives of BOTH physical dipoles. Exact
neutral mutual cancellation precedes every companion/remote estimate. -/
theorem at_time {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Ioo sout H)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) (p:Fin 2):
    let μ:=canonicalTags h 1
    let D:=fun s=>centroid (μ n (tag p 0)) s-centroid (μ n (tag p 1)) s
    DifferentiableAt ℝ D t ∧ ‖deriv D t‖≤
      800*Scales.Gamma q L n*(Scales.d q L n)^2/‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+
      160*Scales.h L^Scales.beta q*Scales.d q L n:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let Γ:=Scales.Gamma q L n
  let V:=ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) (μ n) (fun s=>canonicalVelocity ((h.evolution 1).vorticity s))
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have htH:t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,ht.2.le⟩
  have ht1:t∈Ioo (0:ℝ) 1:=⟨he.1.trans_lt ht.1,ht.2.trans_le hg.1.2⟩
  have hu:=on_unit h h3 1
  have hCur (k:ℕ) (l:Fin 4) (a:ℝ≥0∞):MemLp (μ k l t) a volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hu.1 (hu.2.2 k l).1 ((disk_properties h 1 k l).1 a) t (Ioo_subset_Icc_self ht1)).1
  have hInit:SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength (initial h 1):=Eventually.of_forall (fun x=>congrFun (initial_partition h 1) x)
  have hU:canonicalVelocity ((h.evolution 1).vorticity t)=canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)):=by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N strength hu.1 hu.2.1
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      μ (initial h 1) (fun k _ l=>(hu.2.2 k l).1) hInit (fun k _ l=>(disk_properties h 1 k l).1 1)
      (fun k _ l=>(disk_properties h 1 k l).1 ⊤) t (Ioo_subset_Icc_self ht1) x).2.2.2.1
  have hV (x:Plane):V t x=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t) x:=by
    change canonicalVelocity ((h.evolution 1).vorticity t) x-canonicalVelocity _ x=_
    rw [hU]
    change canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)) x-
      canonicalVelocity (fun y=>∑l:Fin 4,(Scales.Gamma q L n*strength l)*μ n l t y) x=_
    simpa only [Finset.sdiff_self,Finset.sum_empty,add_zero,Γ,ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity] using
      (CanonicalPairExteriorMaterialC1.canonical_split q L hn strength (fun k l=>μ k l t) Finset.univ x
        (fun k _ l=>hCur k l 1) (fun k _ l=>hCur k l ⊤)).2.2
  have hJet:=SourceNeutralPairVectorC1.at_time (by norm_num:(0:ℝ)<1) hu.1 hu.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    Γ (μ n) (initial h 1 n) (fun l=>(hu.2.2 n l).1) (fun l=>(disk_properties h 1 n l).1 1)
    (fun l=>(disk_properties h 1 n l).1 ⊤) (fun l=>(disk_properties h 1 n l).2.2.2)
    (fun l=>(hu.2.2 n l).2.1) p ht1
  have hComp:=(SourceNativeCompanionCrossCenter.on_regime ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1.le hout p).2.2.2
  have hRem:=remote_average ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn htH ht.1.le hout p
  have hRem':‖(∫x,μ n (tag p 0) t x • V t x)-(∫x,μ n (tag p 1) t x • V t x)‖≤
      160*Scales.h L^Scales.beta q*Scales.d q L n:=by simp_rw [hV];exact hRem
  refine ⟨hJet.2.differentiableAt,?_⟩
  rw [hJet.2.deriv]
  exact (norm_add_le _ _).trans (add_le_add hComp hRem')

/-- Actual AC and ORIGINAL physical FTC give every closed outgoing drift,
including entry and zero duration. No endpoint derivative is assumed. -/
theorem drift {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout S:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hS:0≤S) (hEnd:sout+Scales.tau q L n*S≤H) (p:Fin 2):
    let μ:=canonicalTags h 1
    let D:=fun t=>centroid (μ n (tag p 0)) t-centroid (μ n (tag p 1)) t
    ‖D (sout+Scales.tau q L n*S)-D sout‖≤Scales.d q L n*
      (400/(C.c₀^3*C.Kout^2)+160*Scales.h L^Scales.beta q*(Scales.tau q L n*S)):=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  rcases hg.2.1 with ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc0,_,_⟩
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let D:=fun t=>centroid (μ n (tag p 0)) t-centroid (μ n (tag p 1)) t
  let ell:=fun t=>‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
  let A:=fun t=>320*Γ*d/(ell t)^3
  let E:=fun t=>800*Γ*d^2/(ell t)^3+160*Scales.h L^Scales.beta q*d
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hab:sout≤sout+τ*S:=by linarith only [mul_nonneg hτ.le hS]
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have hu:=on_unit h h3 1
  have hCent (i:Fin 4):=CanonicalCentroidC1.centroid_c1 (by norm_num:(0:ℝ)<1) hu.1 hu.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (hu.2.2 n i).1 (memLp_one_iff_integrable.mp ((disk_properties h 1 n i).1 1))
    (disk_properties h 1 n i).2.2.2 (hu.2.2 n i).2.1
  have hAC:AbsolutelyContinuousOnInterval D sout (sout+τ*S):=
    ((hCent (tag p 0)).2.1.sub (hCent (tag p 1)).2.1).mono (by
      rw [uIcc_of_le hab,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
      exact Icc_subset_Icc he.1 (hEnd.trans hg.1.2))
  have hPoint (t:ℝ) (ht:t∈Ioo sout (sout+τ*S)):DifferentiableAt ℝ D t ∧ ‖deriv D t‖≤E t:=
    at_time ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn ⟨ht.1,ht.2.trans_le hEnd⟩ hout p
  have hJet:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo sout (sout+τ*S))),HasDerivAt D (deriv D t) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hPoint t ht).1.hasDerivAt
  have hI:=FinitePlaneACIntegralEquation.plane_integrable hab hAC hJet
  have hDi:IntervalIntegrable (deriv D) volume sout (sout+τ*S):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hI
  have hFTC:=PlanarACIntegralEquation.eq_integral hab hAC hI hJet (sout+τ*S) ⟨hab,le_rfl⟩
  have hCone:=SourceCanonicalCompanionSharp.separation_controls ⟨h3,hv,turn,hm,hg,hcmp⟩ hn hout hEnd
  have hCosts:=SourceSharpCompanionCosts.physical_costs (Scales.Gamma_pos q L n) hd
    (by rfl:τ=d^2/Γ) hS hK hc0 (by norm_num:(0:ℝ)<3/4)
    (Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)).le ell hCone.1 hCone.2
  have hE (t:ℝ):E t=(5*d/2)*A t+160*Scales.h L^Scales.beta q*d:=by dsimp only [E,A];ring
  have hEi:IntervalIntegrable E volume sout (sout+τ*S):=by
    convert (hCosts.1.const_mul (5*d/2)).add (intervalIntegrable_const (c:=160*Scales.h L^Scales.beta q*d)) using 1
    funext t
    exact hE t
  have hCompare:=intervalIntegral.integral_mono_on_of_le_Ioo hab hDi.norm hEi (fun t ht=>(hPoint t ht).2)
  have hPaid:=mul_le_mul_of_nonneg_left hCosts.2.2.2.2.1 (by positivity:0≤5*d/2)
  calc
    _=‖∫t in sout..sout+τ*S,deriv D t‖:=by
      change ‖D (sout+τ*S)-D sout‖=_
      rw [hFTC,add_sub_cancel_left]
    _≤∫t in sout..sout+τ*S,‖deriv D t‖:=intervalIntegral.norm_integral_le_integral_norm hab
    _≤∫t in sout..sout+τ*S,E t:=hCompare
    _=(5*d/2)*(∫t in sout..sout+τ*S,A t)+(τ*S)*(160*Scales.h L^Scales.beta q*d):=by
      simp_rw [hE]
      rw [intervalIntegral.integral_add (hCosts.1.const_mul (5*d/2)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
      ring
    _≤(5*d/2)*(160/(C.c₀^3*C.Kout^2))+(τ*S)*(160*Scales.h L^Scales.beta q*d):=
      add_le_add hPaid le_rfl
    _= _:=by ring

end EulerLean.Patch.SourceNativePairVector
