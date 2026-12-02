import EulerLean.Patch.SourceNativePairExterior
import EulerLean.Patch.HierarchyExteriorCoarseHessian
import EulerLean.Patch.SourceNativeCompanionCrossCenter
import EulerLean.Patch.NeutralPairSourceNorms

/-! Actual total pair exterior spatial coefficients: companion cancellation and remote macro geometry. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairSpatialNorms
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

private theorem hessian_sum {F G:Plane→Plane} {x:Plane}
    (hF:ContDiffAt ℝ (⊤:ℕ∞) F x) (hG:ContDiffAt ℝ (⊤:ℕ∞) G x):
    fderiv ℝ (fderiv ℝ (fun y=>F y+G y)) x=
      fderiv ℝ (fderiv ℝ F) x+fderiv ℝ (fderiv ℝ G) x:=by
  have hF1:ContDiffAt ℝ 1 F x:=hF.of_le (by simp)
  have hG1:ContDiffAt ℝ 1 G x:=hG.of_le (by simp)
  have hEq:fderiv ℝ (fun y=>F y+G y)=ᶠ[𝓝 x] fun y=>fderiv ℝ F y+fderiv ℝ G y:=by
    filter_upwards [hF1.eventually (by norm_num),hG1.eventually (by norm_num)] with y hf hg
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt.fun_add (hg.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hF2:ContDiffAt ℝ 2 F x:=hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hG2:ContDiffAt ℝ 2 G x:=hG.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hdF:HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x:=
    ((hF2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdG:HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x:=
    ((hG2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact ((hdF.fun_add hdG).congr_of_eventuallyEq hEq).fderiv

/-- The actual canonical total-minus-pair Hessian at all original closed
times, retaining the physical d and the index-zero remote bound. -/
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
    ‖fderiv ℝ (fderiv ℝ F) x‖≤3840*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^4+
      256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  have hAll:=SourceNativePairExterior.at_time hreg hL hScale hδ hcone hn hout ht hMargin p j x hx
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let Z:=reference h 1 t+(Scales.R L n:Plane)
  let rad:=C.δloc*Scales.R L n
  let VR:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t)
  let VC:=CanonicalPairCompanionMaterialC1.field Γ strength (μ n) (pair p) t
  let F:=CanonicalPairExteriorMaterialC1.field Γ strength (μ n) (h.evolution 1).vorticity (pair p) t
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
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 htH).2
  have hr:0<rad:=mul_pos hg.2.1.1 (Scales.R_pos L n)
  have hbMacro:centroid (μ n (tag p j)) t∈Metric.closedBall Z rad:=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (memLp_one_iff_integrable.mpr (hp n _).1) (hTop n _)
      (hp n _).2.1 (hMass n _) hr.le (hGeo.coarse n hn _)).2.2
  have hxRemote:x∈Metric.ball (reference h 1 t+(Scales.R L n:Plane)) (2*C.δloc*Scales.R L n):=by
    have hh:=Metric.mem_closedBall.mp hx
    have hm:=Metric.mem_closedBall.mp hbMacro
    have htri:=dist_triangle x (centroid (μ n (tag p j)) t) Z
    apply Metric.mem_ball.mpr
    dsimp only [Z,rad] at *
    linarith only [hh,hm,htri,hMargin,Scales.d_pos q L n]
  have hRinf:ContDiffAt ℝ (⊤:ℕ∞) VR x:=
    (HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) (n:=n) hL hg.2.1.1.le hg.2.1.2.1.le
      strength (fun k l=>μ k l t) (reference h 1 t) (fun k _ l=>(hp k l).1) hGeo.coarse).1.contDiffAt
      (Metric.isOpen_ball.mem_nhds hxRemote)
  have hFinf:ContDiffAt ℝ (⊤:ℕ∞) F x:=hAll.2.1
  have hVC:VC=fun y=>F y-VR y:=by
    funext y
    have hh:F y=VR y+VC y:=hAll.1 y
    rw [hh,add_sub_cancel_left]
  have hCinf:ContDiffAt ℝ (⊤:ℕ∞) VC x:=by rw [hVC];exact hFinf.sub hRinf
  have hHess:fderiv ℝ (fderiv ℝ F) x=fderiv ℝ (fderiv ℝ VR) x+fderiv ℝ (fderiv ℝ VC) x:=by
    have hF:F=fun y=>VR y+VC y:=funext hAll.1
    rw [hF]
    exact hessian_sum hRinf hCinf
  have hHR:‖fderiv ℝ (fderiv ℝ VR) x‖≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=
    (HierarchyExteriorCoarseHessian.finite_field_hessian_bound h3 hL hg.2.1.1.le hg.2.1.2.1.le hn
      strength (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
      (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse hxRemote).2.2
  have hb:centroid (μ n (tag p j)) t=BootstrapFinitePair.centers h 1 n t (tag p j):=
    integral_congr_ae (((hu.2.2 n (tag p j)).2.2 t ht1).mono fun y hy=>congrArg (fun w:ℝ=>w • y) hy)
  have hxStored:x∈Metric.closedBall (BootstrapFinitePair.centers h 1 n t (tag p j)) (Scales.d q L n/4):=by
    change x∈Metric.closedBall (centroid (μ n (tag p j)) t) _ at hx
    rwa [hb] at hx
  have hHC:=SourceCanonicalCompanionSharp.on_regime ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1 hout p j x hxStored
  change ‖fderiv ℝ (fderiv ℝ F) x‖≤_
  rw [hHess]
  have hHC' : ‖fderiv ℝ (fderiv ℝ VC) x‖≤3840*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^4:=hHC.2.2.2.2
  exact (norm_add_le (fderiv ℝ (fderiv ℝ VR) x) (fderiv ℝ (fderiv ℝ VC) x)).trans
    ((add_le_add hHR hHC').trans_eq (add_comm _ _))

/-- Genuine raw L-infinity finiteness precedes the real-valued Hessian bound. -/
theorem hessian_norm {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Icc sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n)
    (p:Fin 2):
    let μ:=canonicalTags h 1
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
      (h.evolution 1).vorticity (pair p) t
    let U:=⋃j:Fin 2,Metric.ball (centroid (μ n (tag p j)) t) (Scales.d q L n/4)
    let A:=3840*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^4+
      256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    MemLp (fderiv ℝ (fderiv ℝ F)) ⊤ ((volume:Measure Plane).restrict U) ∧
    eLpNorm (fderiv ℝ (fderiv ℝ F)) ⊤ ((volume:Measure Plane).restrict U)≤ENNReal.ofReal A ∧
    eLpNorm (fderiv ℝ (fderiv ℝ F)) ⊤ ((volume:Measure Plane).restrict U)<⊤ ∧
    (eLpNorm (fderiv ℝ (fderiv ℝ F)) ⊤ ((volume:Measure Plane).restrict U)).toReal≤A:=by
  let μ:=canonicalTags h 1
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
    (h.evolution 1).vorticity (pair p) t
  let U:=⋃j:Fin 2,Metric.ball (centroid (μ n (tag p j)) t) (Scales.d q L n/4)
  let A:=3840*Scales.Gamma q L n*Scales.d q L n/
    ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^4+
    256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  have hU:IsOpen U:=isOpen_iUnion (fun _=>Metric.isOpen_ball)
  have hAt (x:Plane) (hx:x∈U):ContDiffAt ℝ 2 F x ∧ ‖fderiv ℝ (fderiv ℝ F) x‖≤A:=by
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    have hF:=SourceNativePairExterior.at_time hreg hL hScale hδ hcone hn hout ht hMargin p j x (Metric.ball_subset_closedBall hj)
    exact ⟨hF.2.1.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      at_time hreg hL hScale hδ hcone hn hout ht hMargin p j x (Metric.ball_subset_closedBall hj)⟩
  have hC:ContinuousOn (fderiv ℝ (fderiv ℝ F)) U:=fun x hx=>
    (((hAt x hx).1.fderiv_right (m:=1) (by norm_num)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hBound:∀ᵐx∂((volume:Measure Plane).restrict U),‖fderiv ℝ (fderiv ℝ F) x‖≤A:=by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (hAt x hx).2
  have hRaw:=eLpNormEssSup_le_of_ae_bound (f:=fderiv ℝ (fderiv ℝ F)) hBound
  rw [←eLpNorm_exponent_top] at hRaw
  have hFin:=hRaw.trans_lt ENNReal.ofReal_lt_top
  have hA:0≤A:=by
    have hΓ:=Scales.Gamma_pos q L n
    have hd:=Scales.d_pos q L n
    have hg:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
    have hR:=Real.rpow_pos_of_pos (Scales.R_pos L n) (Scales.nu q-3)
    dsimp only [A]
    positivity
  exact ⟨memLp_top_of_bound (f:=fderiv ℝ (fderiv ℝ F)) (hC.aestronglyMeasurable hU.measurableSet) A hBound,hRaw,hFin,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hA)⟩

/-- The actual full exterior cross quotient has the same sharp spatial
bound as its gradient. Convexity is used only for the actual macro ball. -/
theorem cross_ratio {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Icc sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let μ:=canonicalTags h 1
    let b:=fun j=>centroid (μ n (tag p j)) t
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
      (h.evolution 1).vorticity (pair p) t
    ‖F (b 0)-F (b 1)‖/‖b 0-b 1‖≤320*Scales.Gamma q L n*Scales.d q L n/
      ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+64*Scales.h L^Scales.beta q:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let b:=fun j=>centroid (μ n (tag p j)) t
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
  have hGeo:=(BootstrapStageMaterial.geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone 1 htH).2
  have hbMacro (j:Fin 2):b j∈Metric.closedBall Z rad:=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (memLp_one_iff_integrable.mpr (hp n _).1) (hTop n _)
      (hp n _).2.1 (hMass n _) hr.le (hGeo.coarse n hn _)).2.2
  have hRemote (x:Plane) (hx:x∈Metric.closedBall Z rad):
      DifferentiableAt ℝ VR x ∧ ‖fderiv ℝ VR x‖≤64*Scales.h L^Scales.beta q:=by
    have hx':x∈Metric.closedBall (reference h 1 t+(Scales.R L n:Plane)) (2*C.δloc*Scales.R L n):=by
      change dist x Z≤_ at hx ⊢
      dsimp only [rad] at hx hr
      linarith only [hx,hr]
    have hh:=HierarchyExteriorFiniteGradient.gradient_bound h3 hL hScale hg.2.1.1.le hg.2.1.2.1.le hn
      strength (fun l=>by fin_cases l <;> norm_num [strength]) (fun k l=>μ k l t) (reference h 1 t) x
      (fun k _ l=>(hp k l).1) (fun k _ l=>(hp k l).2.1) (fun k _ l=>hMass k l) hGeo.coarse hx'
    exact ⟨hh.2.1.differentiableAt,hh.2.2⟩
  have hLip:‖VR (b 0)-VR (b 1)‖≤(64*Scales.h L^Scales.beta q)*‖b 0-b 1‖:=
    (convex_closedBall Z rad).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hRemote x hx).1) (fun x hx=>(hRemote x hx).2) (hbMacro 1) (hbMacro 0)
  have hComp:=SourceNativeCompanionCrossCenter.on_regime ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1 hout p
  have hAll:=SourceNativePairExterior.at_time ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn hout ht hMargin p 0
    (b 0) (Metric.mem_closedBall_self (by linarith only [hd]:0≤d/4))
  have hb (l:Fin 4):centroid (μ n l) t=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t ht1).mono fun y hy=>congrArg (fun w:ℝ=>w • y) hy)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn htH ht.1 hout
  have hLen:0<‖b 0-b 1‖:=by
    have hh:(3/4:ℝ)*d≤‖b 0-b 1‖:=by
      simp only [b,hb]
      fin_cases p
      · exact hGeom.first.1
      · exact hGeom.second.1
    exact (mul_pos (by norm_num:(0:ℝ)<3/4) hd).trans_le hh
  change ‖F (b 0)-F (b 1)‖/‖b 0-b 1‖≤_
  apply (div_le_iff₀ hLen).mpr
  have hF (z:Plane):F z=VR z+VC z:=hAll.1 z
  have hs:F (b 0)-F (b 1)=(VR (b 0)-VR (b 1))+(VC (b 0)-VC (b 1)):=by rw [hF,hF];exact add_sub_add_comm _ _ _ _
  rw [hs]
  exact (norm_add_le _ _).trans ((add_le_add hLip hComp.1).trans_eq (by ring))

/-- The literal source spatial coefficient includes the cross quotient.
Both raw essential norms are finite before their real conversion. The
open receiving radius is d/4, i.e. source parameter d/8. -/
theorem source_norms {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Icc sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let d:=Scales.d q L n
    let μ:=canonicalTags h 1
    let b:=fun j t=>centroid (μ n (tag p j)) t
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
      (h.evolution 1).vorticity (pair p)
    let U:=SourceExteriorNormIdentification.neighborhood (d/4) b t
    eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict U)<⊤ ∧
    eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict U)<⊤ ∧
    NeutralPairSourceNorms.spatialNorm (d/8) b F t≤
      320*Scales.Gamma q L n*d/‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^3+64*Scales.h L^Scales.beta q ∧
    NeutralPairSourceNorms.hessianNorm (d/8) b F t≤
      3840*Scales.Gamma q L n*d/‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖^4+
      256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  let d:=Scales.d q L n
  let μ:=canonicalTags h 1
  let b:=fun j t=>centroid (μ n (tag p j)) t
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n)
    (h.evolution 1).vorticity (pair p)
  have hA:=SourceNativePairExterior.spatial_norm hreg hL hScale hδ hcone hn hout ht hMargin p
  have hH:=hessian_norm hreg hL hScale hδ hcone hn hout ht hMargin p
  have hCross:=cross_ratio hreg hL hScale hδ hcone hn hout ht hMargin p
  have hRad:(2:ℝ)*(d/8)=d/4:=by ring
  refine ⟨hA.2.2.1,hH.2.2.1,?_,?_⟩
  · change max (SourceExteriorNormIdentification.spatialNorm (2*(d/8)) b F t)
      (NeutralPairSourceNorms.crossRatio b F t)≤_
    rw [hRad]
    exact max_le hA.2.2.2 hCross
  · change SourceExteriorNormIdentification.hessianNorm (2*(d/8)) b F t≤_
    rw [hRad]
    exact hH.2.2.2

end EulerLean.Patch.SourceNativePairSpatialNorms
