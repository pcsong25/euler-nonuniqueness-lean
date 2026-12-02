import EulerLean.Patch.HierarchyExteriorReferenceConfinementC1
import EulerLean.Patch.StoppedHierarchySeparation

/-!
# Actual exterior-pole distance in the receiver clock

Printed43--44. Genuine original-history exterior confinement precedes
both physical distance bounds. The observer is in the actual doubled
receiver macroball; the pole is the SAME donor exterior path. No nominal
pole, mean equality, distance certificate or forcing bound is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverDonorPoleDistanceHelper
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

private theorem macro_upper {δ R S:ℝ} (hδmax:δ≤1/64)
    (hR:0≤R) (hS:0≤S) (hSR:S≤R/8) (Z X B:Plane)
    (hX:X∈Metric.closedBall (Z+(R:Plane)) (2*δ*R))
    (hB:B∈Metric.closedBall (Z+(S:Plane)) (2*δ*S)):
    ‖X-B‖≤2*R:=by
  have hRS:S≤R:=by linarith
  have he:(Z+(R:Plane))-(Z+(S:Plane))=((R-S:ℝ):Plane):=by push_cast;abel
  have hn:‖(Z+(R:Plane))-(Z+(S:Plane))‖=R-S:=by
    rw [he,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hRS)]
  have hx:‖X-(Z+(R:Plane))‖≤2*δ*R:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hX
  have hb:‖(Z+(S:Plane))-B‖≤2*δ*S:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hB
  have ht:‖X-B‖≤‖X-(Z+(R:Plane))‖+(R-S)+‖(Z+(S:Plane))-B‖:=by
    have h1:=norm_sub_le_norm_sub_add_norm_sub X (Z+(R:Plane)) B
    have h2:=norm_sub_le_norm_sub_add_norm_sub (Z+(R:Plane)) (Z+(S:Plane)) B
    rw [hn] at h2
    linarith only [h1,h2]
  have hδR:=mul_le_mul_of_nonneg_right hδmax hR
  have hδS:=mul_le_mul_of_nonneg_right hδmax hS
  nlinarith only [ht,hx,hb,hδR,hδS,hR,hS]

theorem bounds {T q L δ tin:ℝ}
    (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hSmall:136*Scales.h L^Scales.beta q<δ)
    {k N:ℕ} (hnN:k+1≤N) (htin:tin∈Icc (0:ℝ) T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {Xflow Yflow:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) Xflow Yflow)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ Xflow) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) Xflow)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)
    (hCS:∀i,HasCompactSupport (μ₀ (k+1) i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ (k+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ j i t y=0):
    let Z:=TransportedCanonicalReference.reference T Ω
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) tin
    (∀t∈Icc tin T,
      ‖c t-(Z t+(Scales.R L (k+1):Plane))‖≤
        (δ+136*Scales.h L^Scales.beta q*(t-tin))*Scales.R L (k+1) ∧
      c t∈Metric.ball (Z t+(Scales.R L (k+1):Plane)) (2*δ*Scales.R L (k+1))) ∧
    ∀t∈Icc tin T,∀X:Plane,
      X∈Metric.closedBall (Z t+(Scales.R L k:Plane)) (2*δ*Scales.R L k)→
      let dR:=Scales.d q L k
      let b:=dR⁻¹ • c t
      let D:=‖dR⁻¹ • X-b‖
      D*dR=‖X-c t‖ ∧ 0<D ∧ Scales.R L k/2≤D*dR ∧ D*dR≤2*Scales.R L k:=by
  dsimp only
  let Z:=TransportedCanonicalReference.reference T Ω
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) tin
  have hExterior:=HierarchyExteriorReferenceConfinementC1.bound hT hT1 hq hL hScale hδ hδmax hSmall
    hnN htin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier
  refine ⟨hExterior,?_⟩
  intro t ht X hX
  let dR:=Scales.d q L k
  let D:=‖dR⁻¹ • X-dR⁻¹ • c t‖
  have hd:0<dR:=Scales.d_pos q L k
  have hR:0<Scales.R L k:=Scales.R_pos L k
  have hS:0≤Scales.R L (k+1):=(Scales.R_pos L (k+1)).le
  have hSR:Scales.R L (k+1)≤Scales.R L k/8:=
    StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k)
  have hB:c t∈Metric.closedBall (Z t+(Scales.R L (k+1):Plane)) (2*δ*Scales.R L (k+1)):=
    Metric.ball_subset_closedBall ((hExterior t ht).2)
  have hLow:=StoppedHierarchySeparation.ordered_ball_gap hδ.le hδmax hR.le hS hSR (Z t) X (c t) hX hB
  have hUpper:=macro_upper hδmax hR.le hS hSR (Z t) X (c t) hX hB
  have hNorm:D*dR=‖X-c t‖:=by
    dsimp only [D]
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    field_simp
  refine ⟨hNorm,?_,?_,?_⟩
  · apply (mul_pos_iff_of_pos_right hd).mp
    rw [hNorm]
    exact (half_pos hR).trans_le hLow
  · rw [hNorm]
    exact hLow
  · rw [hNorm]
    exact hUpper

end EulerLean.Patch.ActualReceiverDonorPoleDistanceHelper
