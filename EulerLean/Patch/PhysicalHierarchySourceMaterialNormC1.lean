import EulerLean.Patch.SourceExteriorMaterialNormC1
import EulerLean.Patch.PhysicalHierarchyVelocityC1
import EulerLean.Patch.PhysicalHierarchyMaterialBound
import EulerLean.Patch.TransportedCentroidContinuity

/-!
# Literal physical source B for the actual remote hierarchy field

Source PDF pp.24,30--32. The field retains every four-tag OTHER index
through the inclusive physical cutoff and excludes the ENTIRE observed
configuration. The modeled centers are the ACTUAL transported first
moments. Configuration carriers/localization derive their continuity,
and a strict geometric margin puts ALL receiving closed 2*r balls
inside the genuine open physical observation tube.

Physical source weights are Gamma_n*epsilon_j. The exact P=univ frozen
point identity precedes the actual material bound. INITIAL partition,
probability data and SAME canonical-total RLF/transport derive current
canonical identities and signed material rows inside the proved physical
producer. FULL independent frozen i/receiving j bounds give the literal
B's interior C0, closed-time AE measurability and genuine L1 BEFORE its
physical integral bound. Raw finiteness precedes toReal.

No current decomposition, current norms, supplied centroid continuity,
material/norm/transport certificate, endpoint material jet, closed B C0,
joint time infinity or normalized unit-strength identity is assumed.
Stopped geometry remains honest input; clock normalization and actual
simultaneous finite-family construction are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchySourceMaterialNormC1
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport
open scoped ENNReal Topology

/-- ALL four modeled tags are point vortices with their ORIGINAL
physical Gamma_n strengths. No companion patch term survives P=univ. -/
theorem pointVelocity_eq (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (b : Fin 4 → ℝ → Plane) (t : ℝ) (i : Fin 4) :
    PrescribedExteriorTransport.sourcePointVelocity (fun j => Scales.Gamma q L n*ε j) b
      (fun s => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j s)) t i =
      FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j t) (fun j => b j t) Finset.univ i := by
  simp only [PrescribedExteriorTransport.sourcePointVelocity,FrozenComponentVelocity.physical,
    FrozenComponentVelocity.internal,Finset.sdiff_self,Finset.sum_empty,add_zero]

/-- Actual initial transport/current stopped geometry produce the
literal FULL i-by-j physical source norm, genuine L1 and its sharp bound. -/
theorem material_norm_data {T q L δ c r : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 2*r < δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hsupp : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hPoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i →
      c*Scales.d q L n ≤ ‖centers (μ n) i t-centers (μ n) j t‖)
    (hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let b := centers (μ n)
    let w := fun j => Scales.Gamma q L n*ε j
    let B := SourceExteriorNormIdentification.materialNorm (2*r) w b V
    let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
    ContinuousOn B (Ioo (0 : ℝ) T) ∧
      AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable B ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∫ t in 0..T,B t) ≤ M*T ∧
      ∀ t ∈ Ioo (0 : ℝ) T,
        (Finset.univ.sup (fun i : Fin 4 => eLpNorm (fun x => materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity w b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)))) < ⊤ ∧
        (Finset.univ.sup (fun i : Fin 4 => eLpNorm (fun x => materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity w b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)))) ≤
          ENNReal.ofReal M ∧ B t ≤ M ∧
        ∀ i j x, x ∈ Metric.closedBall (b j t) (2*r) →
          ‖materialJacobian (Function.uncurry V)
            (PrescribedExteriorTransport.sourcePointVelocity w b V t i) (t,x)‖ ≤ B t := by
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let b := centers (μ n)
  let w := fun j => Scales.Gamma q L n*ε j
  let B := SourceExteriorNormIdentification.materialNorm (2*r) w b V
  let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
  have hWidth : 0 ≤ δ*Scales.R L n := mul_nonneg hδ (Scales.R_pos L n).le
  have hM : 0 ≤ M := mul_nonneg (div_nonneg (by norm_num) hc.le)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hcd : 0 < c*Scales.d q L n := mul_pos hc (Scales.d_pos q L n)
  have hOwn (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b i t) (2*δ*Scales.R L n) → μ n i t y=0 := by
    filter_upwards [hcarrier t ht n hnN i] with y hy hout
    apply hy
    intro hyC
    apply hout
    apply Metric.mem_closedBall.mpr
    calc
      dist y (b i t) ≤ dist y (Z t+(Scales.R L n : Plane))+dist (Z t+(Scales.R L n : Plane)) (b i t) := dist_triangle _ _ _
      _ ≤ δ*Scales.R L n+δ*Scales.R L n :=
        add_le_add hyC (by rw [dist_comm]; exact hCenters t ht i)
      _ = _ := by ring
  have hb (i : Fin 4) : ContinuousOn (b i) (Icc (0 : ℝ) T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid (by linarith : 0 ≤ 2*δ*Scales.R L n)
        hflow (htr n hnN i) (h1 n hnN i) (hTop n hnN i) (hmass n hnN i) (hOwn i))
  have hReceive (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) :
      x ∈ Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
    apply Metric.mem_ball.mpr
    calc
      dist x (Z t+(Scales.R L n : Plane)) ≤ dist x (b j t)+dist (b j t) (Z t+(Scales.R L n : Plane)) := dist_triangle _ _ _
      _ ≤ 2*r+δ*Scales.R L n := add_le_add hx (hCenters t ht j)
      _ < _ := by linarith only [hMargin]
  have hQual := PhysicalHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax q N n ε
    hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hsupp hμ hcarrier
  have hTube (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) :
      (t,x) ∈ PhysicalCanonicalGradientC1.domain T L δ n Z :=
    ⟨ht,hReceive t (Ioo_subset_Icc_self ht) j x hx⟩
  have hProps := SourceExteriorMaterialNormC1.properties (by linarith : 0 < 2*r) hcd w hb hPoint
    (V := V) hQual.1 (fun t ht _ => ⟨ht,mem_univ _⟩) hQual.2.1 hQual.2.2.2.1 hTube
  have hActual (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) :
      ‖materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity w b V t i) (t,x)‖ ≤ M := by
    have htC := Ioo_subset_Icc_self ht
    have hbi : b i t ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) :=
      Metric.closedBall_subset_closedBall (by linarith only [hWidth]) (hCenters t htC i)
    have hpt (l : Fin 4) (hl : l ∈ Finset.univ.erase i) : c*Scales.d q L n ≤ ‖b i t-b l t‖ :=
      hPoint t htC i l (Finset.mem_erase.mp hl).1
    have hpatch (l : Fin 4) (hl : l ∈ Finset.univ\(Finset.univ : Finset (Fin 4))) :
        ∀ᵐ y ∂(volume : Measure Plane), μ n l t y ≠ 0 → c*Scales.d q L n ≤ ‖b i t-y‖ := by
      simp only [Finset.sdiff_self,Finset.notMem_empty] at hl
    have hh := PhysicalHierarchyMaterialBound.material_jacobian_bound hT hq hL hScale hδ hδmax hc hc1 hnN ε hε
      hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ hcarrier
      (t,x) (hTube t ht j x hx) (fun l => b l t) Finset.univ i hbi hpt hpatch (hSame t ht)
    change ‖fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (t,x)
      (1,PrescribedExteriorTransport.sourcePointVelocity w b V t i)‖ ≤ M
    rw [show PrescribedExteriorTransport.sourcePointVelocity w b V t i =
      FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j t) (fun l => b l t) Finset.univ i from
        pointVelocity_eq q L N n ε μ b t i]
    exact hh.2.2
  have hBI : Integrable B ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    SourceExteriorMaterialNormC1.integrable (by linarith : 0 < 2*r) hcd w hb hPoint
      (V := V) hQual.1 (fun t ht _ => ⟨ht,mem_univ _⟩) hQual.2.1 hQual.2.2.2.1 hTube
      (integrable_const M) ((ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hActual t ht))
  have hBbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : B t ≤ M := by
    change SourceExteriorNormIdentification.materialNorm (2*r) w b V t ≤ M
    rw [(hProps.2.2 t ht).2.2.1]
    apply SourceExteriorSourceNorms.coefficient_le hM
    intro ij z hz
    apply hActual t ht ij.1 ij.2 (b ij.2 t+z)
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hBae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), B t ≤ M := by
    have hh : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), B t ≤ M :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hBbound t ht)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hIntegral : (∫ t in 0..T,B t) ≤ M*T := by
    have hh := intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBI) intervalIntegrable_const hBae
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  refine ⟨hProps.1,hProps.2.1,hBI,hIntegral,?_⟩
  intro t ht
  refine ⟨(hProps.2.2 t ht).1,?_,hBbound t ht,(hProps.2.2 t ht).2.2.2.2⟩
  rw [(hProps.2.2 t ht).2.1]
  apply ENNReal.ofReal_le_ofReal
  rw [←(hProps.2.2 t ht).2.2.1]
  exact hBbound t ht

end EulerLean.Patch.PhysicalHierarchySourceMaterialNormC1
