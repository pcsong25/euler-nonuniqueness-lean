import EulerLean.Patch.HierarchyExteriorReferenceConfinementC1
import EulerLean.Patch.HierarchyRemoteClockCapsC1

/-!
# One genuine whole convex remote region for the outgoing comparison

Source PDF41--42. Actual original transport derives current probabilities,
weighted first moments and macro-localized centroids. A true first-contact
argument places the actual anchored exterior path in the SAME doubled
macroball; honest numerical core margins place ALL doubled observer balls
there as well. Its convexity justifies EVERY connecting segment before
actual ambient spatial C2/first/second derivatives and sharp caps.

The original clock is tau_n=d_n^2/Gamma_n. The fixed confinement guard
also implies320*h^beta<=1, so physical stage containment gives Md*S<=1.
Neither the connecting region/reference membership, current moment,
spatial derivative, numerical remote cap nor integrated Md budget is input.
Original ages and the SAME whole-history all-label reference are retained.
Honest whole-history macrocarriers and the numeric core margin remain
provisional geometry; pair variance/matching and stopped closure are open.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingRemoteRegionC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem source_data {T q L δ tin S : ℝ} (hT:0<T) (hT1:T≤1)
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hSmall:136*Scales.h L^Scales.beta q<δ)
    {n N:ℕ} (hnN:n≤N) (hS:0≤S) (htin:0≤tin) (hEnd:tin+Scales.tau q L n*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ k j x)
    (hmass:∀k≤N,∀j,(∫x:Plane,μ₀ k j x)=1)
    (hc:∀j,HasCompactSupport (μ₀ n j))
    (hμ:∀j,AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k j t x=0)
    (r:ℝ→ℝ) (hCore:∀s∈Icc (0:ℝ) S,2*(Scales.d q L n*r s)≤δ*Scales.R L n) :
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let Z:=TransportedCanonicalReference.reference T Ω
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let V:=ClusterVarianceDynamics.exteriorField
      (fun j=>Scales.Gamma q L n*Vortex.ConfigurationField.strength j)
      (μ n) (fun t=>canonicalVelocity (Ω t))
    let W:=fun s=>Metric.closedBall (Z (tin+τ*s)+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    0<Md ∧ Md*S≤1 ∧
    τ*HierarchyRemoteClockCapsC1.gradientCap q L≤Md ∧
    τ*d*HierarchyRemoteClockCapsC1.hessianCap q L n≤Md ∧
    ∀s∈Icc (0:ℝ) S,
      (∀j,Integrable (fun x:Plane=>μ n j (tin+τ*s) x • x) volume ∧
        TransportMoment.centroid (μ n j) (tin+τ*s)∈
          Metric.closedBall (Z (tin+τ*s)+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
      Convex ℝ (W s) ∧
      (∀j,Metric.closedBall (TransportMoment.centroid (μ n j) (tin+τ*s)) (2*(d*r s))⊆W s) ∧
      c (tin+τ*s)∈W s ∧
      ∀x∈W s,ContDiffAt ℝ 2 (V (tin+τ*s)) x ∧
        HasFDerivAt (V (tin+τ*s)) (fderiv ℝ (V (tin+τ*s)) x) x ∧
        HasFDerivAt (fderiv ℝ (V (tin+τ*s))) (fderiv ℝ (fderiv ℝ (V (tin+τ*s))) x) x ∧
        ‖fderiv ℝ (V (tin+τ*s)) x‖≤HierarchyRemoteClockCapsC1.gradientCap q L ∧
        ‖fderiv ℝ (fderiv ℝ (V (tin+τ*s))) x‖≤HierarchyRemoteClockCapsC1.hessianCap q L n ∧
        τ*‖fderiv ℝ (V (tin+τ*s)) x‖+τ*d*‖fderiv ℝ (fderiv ℝ (V (tin+τ*s))) x‖≤Md := by
  dsimp only
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let Z:=TransportedCanonicalReference.reference T Ω
  let R:=Scales.R L n
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hd:0<d:=Scales.d_pos q L n
  have hR:0<R:=Scales.R_pos L n
  have ht0:tin∈Icc (0:ℝ) T:=⟨htin,(le_add_of_nonneg_right (mul_nonneg hτ.le hS)).trans hEnd⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S):tin+τ*s∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),by
      have hh:=mul_le_mul_of_nonneg_left hs.2 hτ.le
      linarith only [hh,hEnd]⟩
  have hPower:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hNumeric:320*Scales.h L^Scales.beta q≤1:=by
    linarith only [hSmall,hδmax]
  have hDuration:=HierarchyRemoteClockCapsC1.stage_duration htin hS hEnd hT1
  have hA:τ*HierarchyRemoteClockCapsC1.gradientCap q L≤Md:=by
    dsimp only [HierarchyRemoteClockCapsC1.gradientCap,Md,HierarchyRemoteClockCapsC1.clockCap,τ]
    nlinarith only [mul_nonneg (Scales.tau_pos q L n).le hPower.le]
  have hH:τ*d*HierarchyRemoteClockCapsC1.hessianCap q L n≤Md:=by
    have hh:=(Scales.ExteriorClockCosts.clock_bounds hq (Scales.L_pos_of_log_eight_le hL).le n).2.1
    have hb:=mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num:0≤(256:ℝ)) hτ.le)
    dsimp only [HierarchyRemoteClockCapsC1.hessianCap,Md,HierarchyRemoteClockCapsC1.clockCap,d,τ] at ⊢
    nlinarith only [hb,mul_nonneg (Scales.tau_pos q L n).le hPower.le]
  have hRef:=HierarchyExteriorReferenceConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hSmall hnN ht0
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hcarrier
  refine ⟨hDuration.1,hDuration.2.2 hNumeric,hA,hH,?_⟩
  intro s hs
  let t:=tin+τ*s
  have ht:=hTime s hs
  have hCenters (j:Fin 4):Integrable (fun x:Plane=>μ n j t x • x) volume ∧
      TransportMoment.centroid (μ n j) t∈Metric.closedBall (Z t+(R:Plane)) (δ*R):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN j t ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hC1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (h1 n hnN j) t ht).1
    have hCT:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hC1 hCT hp.2.1
      (hp.2.2.trans (hmass n hnN j)) (mul_nonneg hδ.le hR.le) (hcarrier t ht n hnN j)
    exact ⟨hh.1,hh.2.2⟩
  have hBalls (j:Fin 4):Metric.closedBall (TransportMoment.centroid (μ n j) t) (2*(d*r s))⊆
      Metric.closedBall (Z t+(R:Plane)) (2*δ*R):=by
    intro x hx
    have htri:=dist_triangle x (TransportMoment.centroid (μ n j) t) (Z t+(R:Plane))
    have hcN:=Metric.mem_closedBall.mp (hCenters j).2
    have hxN:=Metric.mem_closedBall.mp hx
    apply Metric.mem_closedBall.mpr
    linarith only [htri,hcN,hxN,hCore s hs]
  refine ⟨hCenters,convex_closedBall _ _,hBalls,
    Metric.ball_subset_closedBall ((hRef t ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),ht.2⟩).2),?_⟩
  intro x hx
  have hr:=HierarchyRemoteClockCapsC1.at_time hq hL hScale hδ hδmax hnN Vortex.ConfigurationField.strength
    (by intro j;fin_cases j <;> norm_num [Vortex.ConfigurationField.strength])
    hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass t ht (Z t) x (hcarrier t ht) hx
  rcases hr with ⟨_,_,_,_,hC2,hFD,hFD2,hAG,hHG,hMG⟩
  exact ⟨hC2,hFD,hFD2,hAG,hHG,hMG⟩
end EulerLean.Patch.HierarchyOutgoingRemoteRegionC1
