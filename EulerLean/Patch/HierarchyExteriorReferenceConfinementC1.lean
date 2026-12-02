import EulerLean.Patch.CanonicalClusterExteriorReferenceC1
import EulerLean.Patch.TransportedCanonicalReference
import EulerLean.Patch.HierarchyReferenceVelocityDifference
import EulerLean.Patch.HierarchyRecenteredExteriorBallC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Foundation.LocalACTrajectoryBarrier
import EulerLean.Euler.RestartedIntervalFlow

/-!
# Genuine whole-cluster exterior-reference confinement

Source PDF34, the endpoint comparison to the common translation, and41,
the actual exterior path used in5.3. The SAME original canonical total
and unsigned tag transports derive current probabilities/weighted first
moments before anchoring c_ext at their actual arithmetic mean at tin.
The reference Z is the genuine ALL-label canonical forward curve through
zero, not an exceptional label of the original RLF.

Only INSIDE the doubled macro disk is the actual relative speed bounded.
Both paths are genuinely AC and satisfy their true interior ODEs before
the existing first-contact barrier is applied to their translated
DIFFERENCE. No future c_ext containment, supplied derivative, interval
restart of the density, phase choice or exterior Euler equation is input.
The fixed numeric136*h^beta<delta is independent of n,N and history.
The entire physical suffix[tin,T] and the original horizon reference are
retained, including tin=T. This result does not close outgoing pair
concentration or the simultaneous stopped geometry/growth regime.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyExteriorReferenceConfinementC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem bound {T q L δ tin : ℝ} (hT:0<T) (hT1:T≤1)
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hSmall:136*Scales.h L^Scales.beta q<δ)
    {n N:ℕ} (hnN:n≤N) (htin:tin∈Icc (0:ℝ) T)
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
        (δ*Scales.R L k)→μ k j t x=0) :
    let Z:=TransportedCanonicalReference.reference T Ω
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    ∀t∈Icc tin T,
      ‖c t-(Z t+(Scales.R L n:Plane))‖≤
        (δ+136*Scales.h L^Scales.beta q*(t-tin))*Scales.R L n ∧
      c t∈Metric.ball (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n) := by
  dsimp only
  let Z:=TransportedCanonicalReference.reference T Ω
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
  let V:=ClusterVarianceDynamics.exteriorField
    (fun j=>Scales.Gamma q L n*Vortex.ConfigurationField.strength j)
    (μ n) (fun t=>canonicalVelocity (Ω t))
  let R:=Scales.R L n
  let U:=136*Scales.h L^Scales.beta q*R
  have hR:0<R:=Scales.R_pos L n
  have hU:0≤U:=mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hR.le
  obtain ⟨_,_,hZAC,hZD⟩:=TransportedCanonicalReference.bounds (q:=3) hT (by norm_num)
    hflow hΩtr hΩ1 hΩTop (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal 3) volume).toReal) le_rfl
  obtain ⟨_,_,_,_,hAnchor,hcAC,_,_,hcJet⟩:=CanonicalClusterExteriorReferenceC1.source_data hT
    hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L n) (μ n) (μ₀ n)
    (htr n hnN) (h1 n hnN) (hTop n hnN) hc hμ htin
  change c tin=SourceMeanCenter.center (μ n) tin at hAnchor
  change AbsolutelyContinuousOnInterval c 0 T at hcAC
  change AbsolutelyContinuousOnInterval Z 0 T at hZAC
  have hCenters (j:Fin 4):ClusterCorrectedTransport.centers (μ n) j tin∈
      Metric.closedBall (Z tin+(R:Plane)) (δ*R):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at tin htin)
      (htr n hnN j tin htin) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hC1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (h1 n hnN j) tin htin).1
    have hCT:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) tin htin).1
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hC1 hCT hp.2.1
      (hp.2.2.trans (hmass n hnN j)) (mul_nonneg hδ.le hR.le) (hcarrier tin htin n hnN j)).2.2
  have hStart:c tin∈Metric.closedBall (Z tin+(R:Plane)) (δ*R):=by
    rw [hAnchor]
    exact HierarchyRecenteredExteriorBallC1.mean_mem_closedBall hCenters
  let f:=fun s=>c (tin+s)-Z (tin+s)
  let v:=fun s=>V (tin+s) (c (tin+s))-canonicalVelocity (Ω (tin+s)) (Z (tin+s))
  have hLen:0≤T-tin:=sub_nonneg.mpr htin.2
  have hAC:AbsolutelyContinuousOnInterval f 0 (T-tin):=by
    change AbsolutelyContinuousOnInterval (fun s=>(fun t=>c t-Z t) (tin+s)) 0 (T-tin)
    have hh:AbsolutelyContinuousOnInterval (fun t=>c t-Z t) tin T:=
      (hcAC.sub hZAC).mono (by
        rw [uIcc_of_le htin.2,uIcc_of_le hT.le]
        exact Icc_subset_Icc htin.1 le_rfl)
    have hEndTime:tin+(T-tin)=T:=by ring
    exact Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
      (f:=fun t=>c t-Z t) (a:=0) (b:=T-tin) (c:=tin)
      (by simpa only [add_zero,hEndTime] using hh)
  have hTime (s:ℝ) (hs:s∈Ioo (0:ℝ) (T-tin)):tin+s∈Ioo (0:ℝ) T:=by
    constructor <;> linarith only [htin.1,hs.1,hs.2]
  have hJet:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 (T-tin))),HasDerivAt f (v s) s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have ht:=hTime s hs
    have hd:HasDerivAt (fun t=>c t-Z t)
        (V (tin+s) (c (tin+s))-canonicalVelocity (Ω (tin+s)) (Z (tin+s))) (tin+s):=
      (hcJet (tin+s) ht).sub (hZD (tin+s) (Ioo_subset_Icc_self ht)).1
    have hShift:HasDerivAt (fun u:ℝ=>tin+u) 1 s:=by
      simpa only [id_eq] using (hasDerivAt_id s).const_add tin
    simpa only [Function.comp_def,one_smul] using hd.scomp s hShift
  have hSpeed:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 (T-tin))),
      f s∈Metric.closedBall (R:Plane) (2*δ*R)→‖v s‖≤U:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs hi
    have ht:=Ioo_subset_Icc_self (hTime s hs)
    have hx:c (tin+s)∈Metric.closedBall (Z (tin+s)+(R:Plane)) (2*δ*R):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,f,sub_sub] using hi
    exact (HierarchyReferenceVelocityDifference.transported_bound hq hL hScale hδ.le hδmax hnN
      Vortex.ConfigurationField.strength (by intro j;fin_cases j <;> norm_num [Vortex.ConfigurationField.strength]) hflow hΩtr μ μ₀ htr hInit h1 hTop
      hpos hmass (tin+s) ht (Z (tin+s)) (c (tin+s)) (hcarrier (tin+s) ht) hx).2.2
  have hInit:‖f 0-(R:Plane)‖≤δ*R:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,f,add_zero,sub_sub] using hStart
  have hSmallTime:δ*R+U*(T-tin)<2*δ*R:=by
    have hRemain:T-tin≤1:=by linarith only [hT1,htin.1]
    have hUT:U*(T-tin)≤U:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRemain hU
    have hUR:U<δ*R:=mul_lt_mul_of_pos_right hSmall hR
    linarith only [hUT,hUR]
  have hBound:=LocalACTrajectoryBarrier.bound_of_local_speed hLen
    (show 0≤δ*R ∧ δ*R<2*δ*R by constructor;positivity;nlinarith only [mul_pos hδ hR])
    hU hAC hInit hJet hSpeed hSmallTime
  intro t ht
  have hs:t-tin∈Icc (0:ℝ) (T-tin):=⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 tin⟩
  have hb:=hBound (t-tin) hs
  have he:‖f (t-tin)-(R:Plane)‖=‖c t-(Z t+(R:Plane))‖:=by
    simp only [f,add_sub_cancel,sub_sub]
  rw [he] at hb
  refine ⟨hb.2.1.trans_eq (by dsimp only [U];ring),Metric.mem_ball.mpr ?_⟩
  rw [dist_eq_norm]
  exact hb.2.1.trans_lt hb.2.2
end EulerLean.Patch.HierarchyExteriorReferenceConfinementC1
