import EulerLean.Patch.NonselfMaterialCentroidCorrection

/-!
# Every spatial order of the ACTUAL centroid-direction material integral

Source PDF p.32, the original integral side of (4.5). All original rows
at the actual raw-centroid derivative are integrable before using the
proved affine correction identity. Initial probability/one/top data and
SAME exact inverse-MP transport derive current norms and canonical field.
Current centroid separation and small source carriers derive every
active-pair gap; no relative-speed or derivative estimate is supplied.

The frozen-direction allorder estimate is used with c=cstar/2 on the
ORIGINAL cstar*d/8 receiving ball. Its analytic allowance 16/cstar
matches the genuine Hessian-times-actual-centroid correction. True
finite derivative equality precedes norm addition. All constants are
fixed before arbitrary m,k,N. This is the actual integral bound; mixed
temporal identification, jointtime infinity and the common stopped
regime remain separate obligations. No endpoint jet is inferred.
-/

noncomputable section
namespace EulerLean.Patch.NonselfActualCentroidMaterialBound
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

def field (q L : ℝ) (N k : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) (i : Fin 4) (t : ℝ) :
    Plane → (Plane →L[ℝ] Plane) :=
  NonselfMaterialCentroidAlgebra.field (NonselfMaterialCentroidIndexing.indices N k i)
    (fun p => Scales.Gamma q L p.1*ε p.2) (fun p => μ p.1 p.2 t)
    (deriv (centroid (μ k i)) t) (canonicalVelocity (Ω t))

theorem all_orders {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      cstar*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hLocal : ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (cstar*Scales.d q L j/32) → μ j l t y=0)
    (x : Plane) (hx : x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/8))
    (m : ℕ) :
    (∀ p ∈ NonselfMaterialCentroidIndexing.indices N k i,
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L p.1*ε p.2)*μ p.1 p.2 t y) x
        (deriv (centroid (μ k i)) t) (canonicalVelocity (Ω t))) volume) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (field q L N k ε μ Ω i t) x ∧
      ‖iteratedFDeriv ℝ m (field q L N k ε μ Ω i t) x‖ ≤
        ((33554432/cstar^4)+(131072/cstar^4)*(16/cstar)^2)*
          (16/cstar)^m*((m+2).factorial : ℝ)/
            ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
  let ν := fun j l => μ j l t
  let b : Fin 4 → Plane := fun l => centroid (μ k l) t
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hcur1 (j : ℕ) (hj : j ≤ N) (l : Fin 4) : MemLp (ν j l) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t htC).1
  have hcurTop (j : ℕ) (hj : j ≤ N) (l : Fin 4) : MemLp (ν j l) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (hTop j hj l) t htC).1
  have hProb (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj l t htC) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hMass (j : ℕ) (hj : j ≤ N) (l : Fin 4) : (∫ y : Plane, ν j l y)=1 :=
    (hProb j hj l).2.2.trans (hmass j hj l)
  have hd := Scales.d_pos q L k
  have hτ := Scales.tau_pos q L k
  have hcd : 0 < cstar*Scales.d q L k := mul_pos hc hd
  have hGap (j : ℕ) (hj : j ≤ N) (l : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), ν j l y ≠ 0 →
        ∀ v ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane), ν j v z ≠ 0 →
          (cstar/2)*Scales.d q L j ≤ ‖y-z‖ := by
    filter_upwards [hLocal j hj l] with y hy hny v hv
    have hyin : y ∈ Metric.closedBall (centroid (μ j l) t) (cstar*Scales.d q L j/32) := by
      by_contra hh
      exact hny (hy hh)
    filter_upwards [hLocal j hj v] with z hz hnz
    have hzin : z ∈ Metric.closedBall (centroid (μ j v) t) (cstar*Scales.d q L j/32) := by
      by_contra hh
      exact hnz (hz hh)
    have hy' : ‖centroid (μ j l) t-y‖ ≤ cstar*Scales.d q L j/32 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hyin
    have hz' : ‖z-centroid (μ j v) t‖ ≤ cstar*Scales.d q L j/32 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hzin
    have ht := (norm_sub_le_norm_sub_add_norm_sub (centroid (μ j l) t) y (centroid (μ j v) t)).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub y z (centroid (μ j v) t)))
    have hjcd := mul_pos hc (Scales.d_pos q L j)
    linarith [hsep j hj l v hv]
  have hPatch (l : Fin 4) (hl : l ∈ Finset.univ.erase i) :
      ∀ᵐ y ∂(volume : Measure Plane), ν k l y ≠ 0 →
        (cstar/2)*Scales.d q L k ≤ ‖b i-y‖ := by
    filter_upwards [hLocal k hkN l] with y hy hn
    have hyin : y ∈ Metric.closedBall (b l) (cstar*Scales.d q L k/32) := by
      by_contra hh
      exact hn (hy hh)
    have hy' : ‖y-b l‖ ≤ cstar*Scales.d q L k/32 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hyin
    linarith [hsep k hkN i l hl,norm_sub_le_norm_sub_add_norm_sub (b i) y (b l)]
  have hRadius := NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hBall : Metric.closedBall (b i) (cstar*Scales.d q L k/8) ⊆
      Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall' (by
      have hh := Metric.mem_closedBall.mp hbi
      linarith only [hh,hRadius,hcd])
  have hbi2 : b i ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall (by have hh := hδ; have hr := Scales.R_pos L k; nlinarith) hbi
  have hxC : ‖x-b i‖ ≤ (cstar/2)*Scales.d q L k/4 := by
    have hh := Metric.mem_closedBall.mp hx
    change ‖x-centroid (μ k i) t‖ ≤ _
    rw [show (cstar/2)*Scales.d q L k/4=cstar*Scales.d q L k/8 by ring]
    simpa only [dist_eq_norm] using hh
  have hOld := NonselfMaterialAllDerivatives.all_orders hq hL hScale hδ hδmax
    (half_pos hc) (by linarith only [hc,hc1] : cstar/2 ≤ 1) hkN ε hε ν b i Z x
    hcur1 hcurTop (fun j hj l => (hProb j hj l).2.1) hMass hcarrier hbi2 (hBall hx)
    hxC hPatch hGap m
  have hCorrection := NonselfMaterialCentroidCorrection.correction_at
    hT hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε i hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ t ht Z hcarrier hbi
    (hsep k hkN i) (hLocal k hkN) x hx m
  obtain ⟨hRows,_,hSmooth,hJet,hNorm⟩ := hCorrection
  refine ⟨fun p hp => (hRows p hp).1,hSmooth,?_⟩
  change iteratedFDeriv ℝ m (field q L N k ε μ Ω i t) x = _ at hJet
  rw [hJet]
  have hFact : (m.factorial : ℝ) ≤ ((m+2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ m+2)
  have hBase : (2097152/(cstar/2)^4)*(8/(cstar/2))^m = (33554432/cstar^4)*(16/cstar)^m := by
    congr 1
    · field_simp
      ring
    · congr 1
      field_simp
      ring
  have hOldNorm := hOld.2.2.2
  rw [hBase] at hOldNorm
  have hOldLarger := hOldNorm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFact (by positivity)) (by positivity))
  calc
    _ ≤ _+_ := norm_add_le _ _
    _ ≤ (33554432/cstar^4)*(16/cstar)^m*((m+2).factorial : ℝ)/
          ((Scales.tau q L k)^2*(Scales.d q L k)^m)+
        ((131072/cstar^4)*(16/cstar)^2)*(16/cstar)^m*((m+2).factorial : ℝ)/
          ((Scales.tau q L k)^2*(Scales.d q L k)^m) := add_le_add hOldLarger hNorm
    _ = _ := by ring
end EulerLean.Patch.NonselfActualCentroidMaterialBound
