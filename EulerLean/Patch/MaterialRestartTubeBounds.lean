import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.TransportedCentroidContinuity

/-!
# Compact physical tube bounds before all restart dates

A continuous center supplies an actual compact moving tube. Genuine
continuity of the physical exterior on its open neighborhood bounds its
speed there. Uniform continuity of the center supplies one time window
before all restart dates, carrying a fixed restart ball into the original
moving tube. This is a geometric intermediate: actual source applications
must derive center continuity from their RLF and transported tag.
-/

noncomputable section
namespace EulerLean.Patch.MaterialRestartTubeBounds
open Set Filter Metric Euler MeasureTheory
open scoped Topology

theorem exists_speed {H r:ℝ} {b:ℝ→Plane}
    (hb:ContinuousOn b (Icc (0:ℝ) H))
    {V:ℝ×Plane→Plane} {S:Set (ℝ×Plane)} (hV:ContinuousOn V S)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈closedBall (b t) r,(t,x)∈S):
    ∃U≥0,∀t∈Icc (0:ℝ) H,∀x∈closedBall (b t) r,‖V (t,x)‖≤U:=by
  let B:Unit→ℝ→Plane:=fun _=>b
  let K:=ClusterSupportTube.componentTube B () H r
  have hK:IsCompact K:=ContinuousCompactExteriorExtension.isCompact_componentTube () hb
  have hKS:K⊆S:=by
    intro p hp
    have hm: p.1∈Icc (0:ℝ) H ∧ p.2∈closedBall (b p.1) r:=
      (ClusterSupportTube.mem_componentTube_iff B () H r p).mp hp
    exact hTube p.1 hm.1 p.2 hm.2
  obtain ⟨U,hU⟩:=hK.exists_bound_of_continuousOn (hV.mono hKS)
  refine ⟨max U 0,le_max_right _ _,?_⟩
  intro t ht x hx
  have hp:(t,x)∈K:=(ClusterSupportTube.mem_componentTube_iff B () H r (t,x)).mpr ⟨ht,hx⟩
  exact (hU (t,x) hp).trans (le_max_left _ _)

/-- One common speed and time window transfer the original moving tube
to all fixed restart centers. The strict spatial margin is retained. -/
theorem exists_uniform_windows {H r:ℝ} (hr:0<r) {b:ℝ→Plane}
    (hb:ContinuousOn b (Icc (0:ℝ) H))
    {V:ℝ×Plane→Plane} {S:Set (ℝ×Plane)} (hV:ContinuousOn V S)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈closedBall (b t) r,(t,x)∈S):
    ∃δ>0,∃U≥0,∀t₀∈Icc (0:ℝ) H,∀t∈Icc (0:ℝ) H,dist t t₀≤δ→
      closedBall (b t₀) (r/4)⊆closedBall (b t) (r/2) ∧
      ∀x∈closedBall (b t₀) (r/4),(t,x)∈S ∧ ‖V (t,x)‖≤U:=by
  obtain ⟨U,hU,hBound⟩:=exists_speed hb hV hTube
  have hUC:=isCompact_Icc.uniformContinuousOn_of_continuous hb
  obtain ⟨δ,hδ,hClose⟩:=Metric.uniformContinuousOn_iff_le.mp hUC (r/4) (by positivity)
  refine ⟨δ,hδ,U,hU,?_⟩
  intro t₀ ht₀ t ht hNear
  have hCenters:dist (b t₀) (b t)≤r/4:=by
    simpa only [dist_comm] using hClose t ht t₀ ht₀ hNear
  have hSubset:closedBall (b t₀) (r/4)⊆closedBall (b t) (r/2):=by
    intro x hx
    have hh:=dist_triangle x (b t₀) (b t)
    have hx':dist x (b t₀)≤r/4:=hx
    change dist x (b t)≤r/2
    linarith only [hh,hx',hCenters]
  refine ⟨hSubset,?_⟩
  intro x hx
  have hx':x∈closedBall (b t) r:=
    closedBall_subset_closedBall (by linarith only [hr]) (hSubset hx)
  exact ⟨hTube t ht x hx',hBound t ht x hx'⟩

/-- For an actual bounded-speed transported compact tag, centroid AC
and the geometric windows are conclusions. A canonical bounded-data
application derives the speed separately from its conserved norms. -/
theorem of_bounded_transport {H r:ℝ} (hH:0<H) (hr:0<r)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:Integrable μ₀ volume) (hCS:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {U₀:ℝ} (hU₀:0≤U₀) (hSpeed:∀t∈Icc (0:ℝ) H,∀x:Plane,‖u t x‖≤U₀)
    {V:ℝ×Plane→Plane} {S:Set (ℝ×Plane)} (hV:ContinuousOn V S)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈closedBall (TransportMoment.centroid μ t) r,(t,x)∈S):
    AbsolutelyContinuousOnInterval (TransportMoment.centroid μ) 0 H ∧
      (∀t∈Icc (0:ℝ) H,Integrable (fun x:Plane=>μ t x • x) volume) ∧
      ∃δ>0,∃U≥0,∀t₀∈Icc (0:ℝ) H,∀t∈Icc (0:ℝ) H,dist t t₀≤δ→
        closedBall (TransportMoment.centroid μ t₀) (r/4)⊆
          closedBall (TransportMoment.centroid μ t) (r/2) ∧
        ∀x∈closedBall (TransportMoment.centroid μ t₀) (r/4),(t,x)∈S ∧ ‖V (t,x)‖≤U:=by
  have hLaw:=IntervalCentroidTransport.centroid_transport hH hflow htransport h1 hCS hμ hu hU₀ hSpeed
  have hb:ContinuousOn (TransportMoment.centroid μ) (Icc (0:ℝ) H):=by
    simpa only [uIcc_of_le hH.le] using hLaw.2.1.continuousOn
  exact ⟨hLaw.2.1,hLaw.2.2.2.2,exists_uniform_windows hr hb hV hTube⟩

/-- The source's genuine provisional own-centroid carrier already
suffices to derive the actual centroid continuity, without any global
regularity or speed assumption on the original field. -/
theorem of_carried_transport {H r Rtag:ℝ} (hr:0<r) (hRtag:0≤Rtag)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉closedBall (TransportMoment.centroid μ t) Rtag→μ t x=0)
    {V:ℝ×Plane→Plane} {S:Set (ℝ×Plane)} (hV:ContinuousOn V S)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈closedBall (TransportMoment.centroid μ t) r,(t,x)∈S):
    ContinuousOn (TransportMoment.centroid μ) (Icc (0:ℝ) H) ∧
      ∃δ>0,∃U≥0,∀t₀∈Icc (0:ℝ) H,∀t∈Icc (0:ℝ) H,dist t t₀≤δ→
        closedBall (TransportMoment.centroid μ t₀) (r/4)⊆
          closedBall (TransportMoment.centroid μ t) (r/2) ∧
        ∀x∈closedBall (TransportMoment.centroid μ t₀) (r/4),(t,x)∈S ∧ ‖V (t,x)‖≤U:=by
  have hb:ContinuousOn (TransportMoment.centroid μ) (Icc (0:ℝ) H):=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid hRtag hflow htransport h1 hTop hmass hCarrier)
  exact ⟨hb,exists_uniform_windows hr hb hV hTube⟩

end EulerLean.Patch.MaterialRestartTubeBounds
