import EulerLean.Patch.SourceChartPhysicalRadiusC1
import EulerLean.Patch.SourceNormalizedMidpointC1

/-!
# Actual physical quiet pair gaps from normalized source charts and cores

Source PDF pp.12,28--34. BOTH actual first moment rows and genuine
probability-dilation centroids precede physical pair localization. The
same small normalized source chart gives half-unit centroid separation;
inverse quasi-measure-preserving dilation gives original physical cores.
Nested AE active-pair gaps then follow by triangle inequalities, retaining
all four labels. No desired center/moment/gap or phase regularity is input.
The interval consumer uses the SAME original flow and literal age0 clock
for every index. It is conditional all-quiet geometry, not a statement
about triggered/pair/arc stages, nonexit or quiet shooting selection.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceChartPhysicalPairGapC1
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic Vortex
open scoped ENNReal

theorem properties {d r:ℝ} (hd:0<d) (μ:Fin 4→Plane→ℝ)
    (hTop:∀j,MemLp (μ j) ⊤ volume) (b:Fin 4→Plane) (R:Fin 4→ℝ)
    (hCarrier:∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b j) (R j)→μ j x=0)
    {A U V θ:ℝ} {ξ:Plane}
    (hA:|A-1|≤1/16) (hU:|U|≤1/16) (hV:|V|≤1/16) (hξ:‖ξ‖≤1/16)
    (hChart:CenteredChart.axesCLM (fun j=>center (density d 1 (μ j)))=
      FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)))
    (hCore:∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.ball (center (density d 1 (μ j))) r→density d 1 (μ j) y=0):
    (∀j,Integrable (fun x:Plane=>μ j x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ j) y • y) volume ∧
      center (density d 1 (μ j))=d⁻¹ • center (μ j)) ∧
    (∀i j:Fin 4,i≠j→d/2≤‖center (μ i)-center (μ j)‖) ∧
    (∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ j)) (d*r)→μ j x=0) ∧
    ∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),μ i y≠0→
      ∀j∈Finset.univ.erase i,∀ᵐz∂(volume:Measure Plane),μ j z≠0→
        (1/2-2*r)*d≤‖y-z‖:=by
  have hMom (j:Fin 4):=SourceProbabilityMoments.centroid hd (hTop j) (hCarrier j)
  let ν:Fin 4→Plane→ℝ:=fun j=>density d 1 (μ j)
  let y:Fin 4→Plane:=fun j=>center (ν j)
  have hReconstruction:=OffsetErrors.configuration_reconstruction y
  have hNormalized (i j:Fin 4) (hij:i≠j):(1/2:ℝ)≤‖y i-y j‖:=by
    have hi:=congrFun hReconstruction i
    have hj:=congrFun hReconstruction j
    rw [hChart] at hi hj
    have he:y i-y j=CenteredGeometry.configuration A U V θ ξ i-
        CenteredGeometry.configuration A U V θ ξ j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.2 i j hij
  have hPhysical (j:Fin 4):center (μ j)=d • y j:=by
    dsimp only [y,ν]
    rw [(hMom j).2.2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hSeparation (i j:Fin 4) (hij:i≠j):d/2≤‖center (μ i)-center (μ j)‖:=by
    rw [hPhysical,hPhysical,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact (by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (hNormalized i j hij) hd.le)
  have hPhysicalCore (j:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ j)) (d*r)→μ j x=0:=by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (inv_ne_zero hd.ne')).ae
      (hCore j)] with x hx
    intro hout
    have hNot:d⁻¹ • x∉Metric.ball (center (density d 1 (μ j))) r:=by
      intro hin
      rw [Metric.mem_ball,dist_eq_norm,(hMom j).2.2,←smul_sub,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hd).le] at hin
      have hh:=mul_lt_mul_of_pos_left hin hd
      rw [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] at hh
      exact hout (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh.le))
    have hz:=hx hNot
    change (d^2/1)*μ j (d • (d⁻¹ • x))=0 at hz
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  refine ⟨hMom,hSeparation,hPhysicalCore,?_⟩
  intro i
  filter_upwards [hPhysicalCore i] with y hy hActive j hj
  have hyCore:‖y-center (μ i)‖≤d*r:=by
    have hm:y∈Metric.closedBall (center (μ i)) (d*r):=by
      by_contra hout
      exact hActive (hy hout)
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hm
  filter_upwards [hPhysicalCore j] with z hz hzActive
  have hzCore:‖z-center (μ j)‖≤d*r:=by
    have hm:z∈Metric.closedBall (center (μ j)) (d*r):=by
      by_contra hout
      exact hzActive (hz hout)
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hm
  have hsep:=hSeparation i j (Finset.ne_of_mem_erase hj).symm
  have ht1:=norm_sub_le_norm_sub_add_norm_sub (center (μ i)) y (center (μ j))
  rw [norm_sub_rev (center (μ i)) y] at ht1
  have ht2:=norm_sub_le_norm_sub_add_norm_sub y z (center (μ j))
  nlinarith only [hsep,ht1,ht2,hyCore,hzCore]

/-- Actual original-flow data and all-quiet charts derive a fixed quarter gap
at ALL closed physical times, with the original nested AE orientations. -/
theorem all_times {T q L r:ℝ} (hrmax:r≤1/32) {N:ℕ}
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (b:ℝ→ℕ→Fin 4→Plane) (R:ℝ→ℕ→Fin 4→ℝ)
    (hCarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (b t k j) (R t k j)→μ k j t x=0)
    (hQuiet:∀k≤N,∀s∈Icc (0:ℝ) (T/Scales.tau q L k),
      let ν:=SourceNormalizationExteriorC1.components 0 (Scales.tau q L k) (Scales.d q L k) (μ k)
      (∃A U V θ:ℝ,∃ξ:Plane,|A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖ξ‖≤1/16 ∧
        CenteredChart.axesCLM (fun j=>ClusterCorrectedTransport.centers ν j s)=
          FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
      ∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (ClusterCorrectedTransport.centers ν j s) r→ν j s x=0):
    ∀t∈Icc (0:ℝ) T,∀k≤N,∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),μ k i t y≠0→
      ∀j∈Finset.univ.erase i,∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→
        (1/4:ℝ)*Scales.d q L k≤‖y-z‖:=by
  intro t ht k hk
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let s:=t/τ
  have hd:0<d:=Scales.d_pos q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hs:s∈Icc (0:ℝ) (T/τ):=
    ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hTime:SourceNormalizationJetsC1.time 0 τ s=t:=by
    dsimp only [SourceNormalizationJetsC1.time,s];field_simp;ring
  obtain ⟨⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hChart⟩,hCore⟩:=hQuiet k hk s hs
  change CenteredChart.axesCLM
    (fun j=>center (density d 1 (μ k j (SourceNormalizationJetsC1.time 0 τ s))))=_ at hChart
  rw [hTime] at hChart
  change ∀j,∀ᵐx∂(volume:Measure Plane),
    x∉Metric.ball (center (density d 1 (μ k j (SourceNormalizationJetsC1.time 0 τ s)))) r→
      density d 1 (μ k j (SourceNormalizationJetsC1.time 0 τ s)) x=0 at hCore
  rw [hTime] at hCore
  have hData:=properties hd (fun j=>μ k j t)
    (fun j=>(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (hTop k hk j) t ht).1)
    (b t k) (R t k) (hCarrier t ht k hk) hA hU hV hξ hChart hCore
  have hLower:(1/4:ℝ)*d≤(1/2-2*r)*d:=by nlinarith only [hrmax,hd]
  intro i
  exact (hData.2.2.2 i).mono (fun y hy hActive j hj=>
    (hy hActive j hj).mono (fun z hz hzActive=>hLower.trans (hz hzActive)))

end EulerLean.Patch.SourceChartPhysicalPairGapC1
