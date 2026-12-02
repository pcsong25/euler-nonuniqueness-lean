import EulerLean.Patch.BootstrapMaterialRadius
import EulerLean.Patch.BootstrapNativePatchContinuity
import EulerLean.Patch.BootstrapInitialChart
import EulerLean.Patch.BootstrapInitialPatches
import EulerLean.Vortex.SourceQuietChartInterior
import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.SourceChartBootstrap
import EulerLean.Patch.BootstrapInitialActionSlope

/-! A positive original physical prefix for the inputs of the native
chart action estimate. No linear-in-time action bound is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialPhysicalSeed
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapMaterialRadius
open BootstrapFiniteSections BootstrapInitialSections CorrectedEnergyStatic HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

theorem exists_prefix {q L B ψ Cvar δ r:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {v:VortexState} (h3:3≤q) (hp:Prepared h B v ψ) (mode:Fin 2)
    (hn:n≤N) (hm:mode=0 ∨ n<N) (hw:B*ReferenceBox.width q L n<1/16)
    (hr:eta q L n<r) (hv:1≤Cvar)
    (hMacro0:∀k≤N,∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode k i 0) ⊆
      Metric.ball (reference h mode 0+(R L k:Plane)) (δ*R L k)):
    ∃T>0,T≤1 ∧ ∀t∈Icc (0:ℝ) T,
      (∀k≤N,∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode k i t) ⊆
        Metric.ball (reference h mode t+(R L k:Plane)) (δ*R L k)) ∧
      (∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆
        Metric.ball (center (tags h mode n i t)) (r*d q L n)) ∧
      axes q L n (tags h mode) t∈SourceQuietChartClosure.sourceBox ∧
      (∑i:Fin 4,variance (tags h mode n i t))<4*Cvar*(a q L n)^2:=by
  have h0:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have hMacro:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀k:Fin (N+1),∀i:Fin 4,
      radius h mode k i (fun t=>reference h mode t+(R L k:Plane)) t<δ*R L k:=
    eventually_all.mpr (fun k=>eventually_all.mpr (fun i=>
      ((macro_continuous h h3 mode k i) 0 h0).eventually_lt continuousWithinAt_const
        ((support_ball_iff h h3 mode k i _ h0).mp (hMacro0 k (Nat.le_of_lt_succ k.isLt) i))))
  have hCore0 (i:Fin 4):SourceEssentialSupport.essentialSupport (tags h mode n i 0) ⊆
      Metric.ball (center (tags h mode n i 0)) (r*d q L n):=by
    rw [BootstrapInitialPatches.support,show center (tags h mode n i 0)=h.initialCenters mode n i from
      congrFun (centers_zero h mode n) i]
    apply Metric.closedBall_subset_ball
    rw [Scales.a]
    nlinarith only [mul_lt_mul_of_pos_left hr (d_pos q L n)]
  have hCore:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,∀i:Fin 4,
      radius h mode n i (fun t=>center (tags h mode n i t)) t<r*d q L n:=
    eventually_all.mpr (fun i=>((core_continuous h h3 mode n i) 0 h0).eventually_lt continuousWithinAt_const
      ((support_ball_iff h h3 mode n i _ h0).mp (hCore0 i)))
  obtain ⟨u,hu,he⟩:=BootstrapInitialChart.prepared_axes hp h3 mode hn hm
  have hBox0:axes q L n (tags h mode) 0∈interior SourceQuietChartClosure.sourceBox:=by
    rw [he]
    exact SourceQuietChartInterior.inverse_mem_interior _ (by norm_num) (hu.trans_lt hw) (by norm_num) (by norm_num)
  have hBox:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,axes q L n (tags h mode) t∈SourceQuietChartClosure.sourceBox:=
    ((axes_continuous h h3 mode n) 0 h0).eventually (mem_interior_iff_mem_nhds.mp hBox0)
  have hVarC:ContinuousOn (fun t=>∑i:Fin 4,variance (tags h mode n i t)) (Icc (0:ℝ) 1):=
    continuousOn_finsetSum _ (fun i _=>(BootstrapNativePatchContinuity.central_moment_continuous h h3 mode n i 2).2)
  have hVar0:(∑i:Fin 4,variance (tags h mode n i 0))=2*(a q L n)^2:=by
    have hi (i:Fin 4):variance (tags h mode n i 0)=(a q L n)^2/2:=
      ((VarianceConcentration.variance_deficit_congr (tag_zero h mode n i) (eta q L n)).1).trans
        (InitialClusterEnergy.variance_translatedDensity (a_pos q L n) (h.initialCenters mode n i)).2
    simp_rw [hi]
    norm_num [Fin.sum_univ_succ]
    ring
  have hVar:∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,(∑i:Fin 4,variance (tags h mode n i t))<4*Cvar*(a q L n)^2:=
    (hVarC 0 h0).eventually_lt continuousWithinAt_const (by
      change (∑i:Fin 4,variance (tags h mode n i 0))<4*Cvar*(a q L n)^2
      rw [hVar0]
      nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (a q L n)),sq_pos_of_pos (a_pos q L n)])
  have hAll:=hMacro.and (hCore.and (hBox.and hVar))
  obtain ⟨ε,hε,hεAll⟩:=Metric.mem_nhdsWithin_iff.mp hAll
  let T:=min (ε/2) (1/2:ℝ)
  have hT:0<T:=lt_min (half_pos hε) (by norm_num)
  have hT1:T≤1:=(min_le_right _ _).trans (by norm_num)
  refine ⟨T,hT,hT1,?_⟩
  intro t ht
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hte:t∈Metric.ball (0:ℝ) ε:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  obtain ⟨hM,hC,hB,hV⟩:=hεAll ⟨hte,ht1⟩
  refine ⟨?_,fun i=>(support_ball_iff h h3 mode n i _ ht1).mpr (hC i),hB,hV⟩
  intro k hk i
  exact (support_ball_iff h h3 mode k i _ ht1).mpr (hM ⟨k,by omega⟩ i)

/-- The exact original open radius is retained under spatial dilation.
This is the existing native carrier calculation with its physical guards
supplied directly, before any time-proportional action assumption. -/
private theorem normalized_carrier {q L t r δ:ℝ} {N n:ℕ} {hq:1<q}
    (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (i:Fin 4) (ht:t∈Icc (0:ℝ) 1)
    (hMacro:∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (reference h mode t+(R L n:Plane)) (δ*R L n)→
      BootstrapFiniteMaterial.canonicalTags h mode n i t x=0)
    (hCore:SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆
      Metric.ball (center (tags h mode n i t)) (r*d q L n)):
    ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
      (center (CanonicalSpatialRescaling.density (d q L n) 1
        (BootstrapFiniteMaterial.canonicalTags h mode n i t))) r→
      CanonicalSpatialRescaling.density (d q L n) 1
        (BootstrapFiniteMaterial.canonicalTags h mode n i t) x=0:=by
  have hd:=d_pos q L n
  have one:=BootstrapFiniteMaterial.on_unit h h3 mode
  have hTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at one.1 (one.2.2 n i).1
    ((BootstrapFiniteMaterial.disk_properties h mode n i).1 ⊤) t ht).1
  have hCenter:=(SourceProbabilityMoments.centroid hd hTop hMacro).2.2
  have he:=(one.2.2 n i).2.2 t ht
  have hc:center (BootstrapFiniteMaterial.canonicalTags h mode n i t)=center (tags h mode n i t):=
    integral_congr_ae (he.mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have hp:=BootstrapFiniteMaterial.vanishes_off h3 mode n i ht hCore
  rw [←hc] at hp
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) hd.ne').ae hp] with x hx
  intro hout
  have hNot:d q L n • x∉Metric.ball (center (BootstrapFiniteMaterial.canonicalTags h mode n i t)) (r*d q L n):=by
    intro hin
    apply hout
    rw [Metric.mem_ball,dist_eq_norm,hCenter]
    have hh:d q L n • x-center (BootstrapFiniteMaterial.canonicalTags h mode n i t)=
        d q L n • (x-(d q L n)⁻¹ • center (BootstrapFiniteMaterial.canonicalTags h mode n i t)):=by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [Metric.mem_ball,dist_eq_norm,hh,norm_smul,Real.norm_of_nonneg hd.le,mul_comm r] at hin
    exact (mul_lt_mul_iff_of_pos_left hd).mp hin
  simp only [CanonicalSpatialRescaling.density,hx hNot,mul_zero]

/-- A real positive chart-action prefix on the SAME original histories.
All interval guards are derived from their strict initial disk data.
In particular the target linear action estimate is not an input. -/
theorem exists_shape_prefix {q L B ψ Cvar δ r:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {v:VortexState} (h3:3≤q) (hp:Prepared h B v ψ) (mode:Fin 2)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hCvar:1≤Cvar) (hrmax:r≤1/16)
    (hn:n≤N) (hm:mode=0 ∨ n<N) (hw:∀j:ℕ,B*ReferenceBox.width q L j<1/16)
    (hr:eta q L n<r) (hMargin:4*(d q L n*r)<δ*R L n)
    (hMacro0:∀k≤N,∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode k i 0) ⊆
      Metric.ball (reference h mode 0+(R L k:Plane)) (δ*R L k)):
    ∃T>0,T≤1 ∧ SourceChartBootstrap.ShapeBounds q L Cvar T n
      (BootstrapFiniteMaterial.canonicalTags h mode):=by
  obtain ⟨T,hT,hT1,hOn⟩:=exists_prefix h3 hp mode hn hm (hw n) hr hCvar hMacro0
  let μ:=BootstrapFiniteMaterial.canonicalTags h mode
  let μ₀:=BootstrapFiniteMaterial.initial h mode
  let Ω:=(h.evolution mode).vorticity
  let Ω0:=SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)
  have one:=BootstrapFiniteMaterial.on_unit h h3 mode
  have hdisk:=BootstrapFiniteMaterial.disk_properties h mode
  have ht1 {t:ℝ} (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hMacro (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (reference h mode t+(R L k:Plane)) (δ*R L k)→
        μ k i t x=0:=BootstrapFiniteMaterial.vanishes_off h3 mode k i (ht1 ht)
          ((hOn t ht).1 k hk i |>.trans Metric.ball_subset_closedBall)
  have hVar (t:ℝ) (ht:t∈Icc (0:ℝ) T):(∑i:Fin 4,variance (μ n i t))≤4*Cvar*(a q L n)^2:=by
    have he (i:Fin 4):variance (μ n i t)=variance (tags h mode n i t):=
      (VarianceConcentration.variance_deficit_congr ((one.2.2 n i).2.2 t (ht1 ht)) (eta q L n)).1
    simp_rw [he]
    exact (hOn t ht).2.2.2.le
  have hz:=TransportedCanonicalReference.bounds
    (M:=(eLpNorm Ω0 1 volume).toReal+(eLpNorm Ω0 (ENNReal.ofReal q) volume).toReal)
    zero_lt_one (by linarith only [h3]) one.1 one.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) le_rfl
  obtain ⟨Uinit,hUinit,hDisk⟩:=BootstrapChartMaterial.prepared_chart_disks hp hn mode hm (fun j=>(hw j).le)
  have hSupp (s:ℝ) (hs:s∈Icc (0:ℝ) (T/tau q L n)):
      let t:=SourceNormalizationJetsC1.time 0 (tau q L n) s
      ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (center (CanonicalSpatialRescaling.density (d q L n) 1 (μ n i t))) r→
        CanonicalSpatialRescaling.density (d q L n) 1 (μ n i t) x=0:=by
    let t:=SourceNormalizationJetsC1.time 0 (tau q L n) s
    have ht:t∈Icc (0:ℝ) T:=by
      dsimp only [t,SourceNormalizationJetsC1.time,zero_add]
      simp only [zero_add]
      refine ⟨mul_nonneg (tau_pos q L n).le hs.1,?_⟩
      simpa only [mul_comm] using (le_div_iff₀ (tau_pos q L n)).mp hs.2
    exact fun i=>normalized_carrier h h3 mode i (ht1 ht) (hMacro t ht n hn i) ((hOn t ht).2.1 i)
  refine ⟨T,hT,hT1,?_⟩
  exact (SourceChartBootstrap.shape_bounds hT hT1 h3 hL hScale hδ hδmax (zero_le_one.trans hCvar)
    ((eta_pos q L n).trans hr) hrmax hn hMargin
    (one.1.restrict hT.le hT1) (one.2.1.restrict hT1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    μ μ₀ (fun k _ i=>(one.2.2 k i).1.restrict hT1)
    (Eventually.of_forall (congrFun (BootstrapFiniteMaterial.initial_partition h mode)))
    (fun k _ i=>(hdisk k i).1 1) (fun k _ i=>(hdisk k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (hdisk k i).2.1)
    (fun k _ i=>(hdisk k i).2.2.1) (fun k _ i=>(hdisk k i).2.2.2)
    (fun k _ i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict
      (one.2.2 k i).2.1 hT1)
    (reference h mode) (hz.1.continuous.continuousOn) hMacro hVar
    (R L n:Plane) Uinit 0 hUinit hDisk
    (fun t ht=>by
      rw [BootstrapChartMaterial.canonical_axes h h3 mode n (ht1 ht)]
      exact (hOn t ht).2.2.1)
    hSupp).1

private theorem physical_action_eq {q L t:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (ht:t∈Icc (0:ℝ) 1):
    SourceActionRotationC0.action (d q L n) (BootstrapFiniteMaterial.canonicalTags h mode n) t=
      action q L n (tags h mode) t:=by
  have hc (i:Fin 4):center (BootstrapFiniteMaterial.canonicalTags h mode n i t)=center (tags h mode n i t):=
    integral_congr_ae (((BootstrapFiniteMaterial.on_unit h h3 mode).2.2 n i).2.2 t ht |>.mono
      (fun x hx=>congrArg (fun a:ℝ=>a • x) hx))
  have hN:=BootstrapFiniteSections.normalized_center h h3 mode n
  have hhalf (a b:Plane):((d q L n)⁻¹ • a-(d q L n)⁻¹ • b)/(2:Plane)=
      (2*d q L n)⁻¹ • (a-b):=by
    simp only [Complex.real_smul,div_eq_mul_inv]
    push_cast
    simp only [mul_inv_rev]
    ring
  change Intrinsic.A ((2*d q L n)⁻¹ • (center (BootstrapFiniteMaterial.canonicalTags h mode n 0 t)-
    center (BootstrapFiniteMaterial.canonicalTags h mode n 1 t)))
    ((2*d q L n)⁻¹ • (center (BootstrapFiniteMaterial.canonicalTags h mode n 2 t)-
    center (BootstrapFiniteMaterial.canonicalTags h mode n 3 t)))=
    Intrinsic.A ((center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n 0 t))-
      center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n 1 t)))/2)
    ((center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n 2 t))-
      center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n 3 t)))/2)
  simp_rw [hc,hN 0 ht,hN 1 ht,hN 2 ht,hN 3 ht,hhalf]

/-- The physical estimate pays the initial action rate with its genuine
uniform coefficient. This yields the required strict linear action guard
on a POSITIVE original prefix for every larger fixed allowance. -/
theorem exists_action_prefix {q L B ψ Cvar δ r:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {v:VortexState} (h3:3≤q) (hp:Prepared h B v ψ) (mode:Fin 2)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hCvar:1≤Cvar) (hrmax:r≤1/16)
    (hn:n≤N) (hm:mode=0 ∨ n<N) (hw:∀j:ℕ,B*ReferenceBox.width q L j<1/16)
    (hr:eta q L n<r) (hMargin:4*(d q L n*r)<δ*R L n)
    (hMacro0:∀k≤N,∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h mode k i 0) ⊆
      Metric.ball (reference h mode 0+(R L k:Plane)) (δ*R L k)):
    let b:=Scales.h L^beta q+(eta q L n)^2/tau q L n
    let CA:=HierarchySourceActionIntegralC1.actionConstant Cvar
    |BootstrapInitialActionSlope.rate h mode n 0|≤CA*b ∧
      ∃T>0,T≤1 ∧ (∀t∈Icc (0:ℝ) T,|action q L n (tags h mode) t-1|≤CA*b*t) ∧
        ∀A:ℝ,CA<A → ∀t∈Ioc (0:ℝ) T,|action q L n (tags h mode) t-1|<A*b*t:=by
  obtain ⟨T,hT,hT1,hShape⟩:=exists_shape_prefix h3 hp mode hL hScale hδ hδmax hCvar hrmax hn hm hw hr hMargin hMacro0
  let b:=Scales.h L^beta q+(eta q L n)^2/tau q L n
  let CA:=HierarchySourceActionIntegralC1.actionConstant Cvar
  have hBound (t:ℝ) (ht:t∈Icc (0:ℝ) T):|action q L n (tags h mode) t-1|≤CA*b*t:=by
    have hh:=((hShape.2.2.2 t ht).2.2.1)
    rw [physical_action_eq h h3 mode ⟨ht.1,ht.2.trans hT1⟩] at hh
    exact hh
  have hA0:=BootstrapInitialActionSlope.prepared_action_zero h3 hp mode hn hm (hw n).le
  have hRate:=BootstrapInitialActionSlope.rate_le_of_bound h h3 mode n hT hT1
    (fun t ht=>by rw [hA0];exact hBound t ⟨ht.1.le,ht.2⟩)
  refine ⟨hRate,T,hT,hT1,hBound,?_⟩
  intro A hCA t ht
  have hb:0<b:=add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _)
    (div_nonneg (sq_nonneg _) (tau_pos q L n).le)
  exact (hBound t ⟨ht.1.le,ht.2⟩).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hCA hb) ht.1)

end EulerLean.Patch.BootstrapInitialPhysicalSeed
