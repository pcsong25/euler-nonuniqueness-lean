import EulerLean.Patch.SourceNormalizedCentroidErrorC1
import EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Vortex.PerturbedSourceShapeRate

/-!
# Actual normalized hierarchy source shape rate

Source PDF pp.23--24,33--34, (3.11),(4.7). One constant is chosen BEFORE
all scales, cutoffs, original histories and phase anchors. SAME original
canonical-total/tag transport and INITIAL partition/probability data
produce actual normalized centroid jets and genuine weighted variances.
The actual remote field is identified before spatial differentiation;
ONE convex region gives its true 64*tau*h^beta derivative bound.

The actual fixed-chart chain rule then supplies the source shape jet,
with quadratic midpoint error and the actual variance/Hessian error.
The anchor theta0 stays FIXED with its honest phase guard. No phase
rechoice, Pe, current norm/probability, desired jet/error/field identity,
concentration, endpoint jet or numerical source budget is an input.
This selected-time result is not an integrated shape-growth conclusion.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceShapeRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- Original hierarchy transport gives a true fixed-anchor shape jet and error. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) := by
  obtain ⟨C₀,hC₀,hShape⟩ := PerturbedSourceShapeRate.exists_bound
  refine ⟨64*C₀,by positivity,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vp := ClusterVarianceDynamics.exteriorField (fun j => Scales.Gamma q L n*strength j) (μ n)
    (fun t => canonicalVelocity (Ω t))
  let W := velocity tin τ d Vp
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hε (j : Fin 4) : |strength j|=1 := by fin_cases j <;> norm_num [strength]
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  have hsC := Ioo_subset_Icc_self hs
  have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hsC.1),
      by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le,hEnd]⟩
  let U := Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  have hCurrent (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Integrable (μ k j (time tin τ s)) volume :=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) _ ht).1
  have hVp : Vp (time tin τ s)=HierarchyExteriorFiniteGradient.field q L N n strength
      (fun k j => μ k j (time tin τ s)) := by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN strength hflow hΩtr μ μ₀
      htr hInit h1 hTop _ ht x).2.2
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (Vp (time tin τ s)) U := by
    rw [hVp]
    exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
      (fun k j => μ k j (time tin τ s)) Z hCurrent hcarrier).1
  have hTube (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers (μ n) j (time tin τ s)) (d*(2*r))) : x ∈ U := by
    have htri := dist_triangle x (centers (μ n) j (time tin τ s)) (Z+(Scales.R L n : Plane))
    have hxc := Metric.mem_closedBall.mp hx
    have hbc := Metric.mem_closedBall.mp (hCenters j)
    change dist x (Z+(Scales.R L n : Plane)) < 2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  have hError := SourceNormalizedCentroidErrorC1.bound_at (τ := τ) hT hd (Scales.Gamma_pos q L n) rfl hS htin hEnd
    hflow hΩtr hΩ1 hΩTop strength hε (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
    (hpos n hnN) (hmass n hnN) (hc n hnN) (hμ n hnN) s hs hr hell hrl hsupp hsep Metric.isOpen_ball hSlice hTube
  have hW : W s=Vn s := funext (fun x => (hError.1 x).symm)
  have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) W s=
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s := by
    change (eLpNorm (fderiv ℝ (fderiv ℝ (W s))) ⊤ _).toReal=
      (eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ _).toReal
    rw [hW]
  have hPoint (i : Fin 4) : PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) W s i=
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i := by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,hW]
  let I := fun j => CorrectedEnergyStatic.variance (ν j s)
  let H := SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
  have hVarI (j : Fin 4) : Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume := by
    have hTopN : MemLp (ν j s) ⊤ volume := SpatialLpScaling.memLp_density hd 1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ ht).1
    have hsC : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers ν j s) r → ν j s x=0 :=
      (hsupp j).mono (fun x hx hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin)))
    have hMoment : ContinuousOn (fun x : Plane => ‖x-centers ν j s‖^2)
        (Metric.closedBall (centers ν j s) r) := by fun_prop
    simpa only [smul_eq_mul] using CenteredDensityEstimate.integrable_weighted hTopN hsC hMoment
  have hI (j : Fin 4) : 0 ≤ I j := by
    have hp := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hNpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν j s x := by
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hp.2.1]
        with x hx
      exact mul_nonneg (by positivity : 0 ≤ d^2/1) hx
    exact integral_nonneg_of_ae (hNpos.mono (fun x hx => mul_nonneg hx (sq_nonneg _)))
  let E := (1024/ell^3+H)*(∑ j, I j)
  let e := fun j => deriv (centroid (ν j)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
  have hE (j : Fin 4) : ‖e j‖ ≤ E := by
    have hh := (hError.2.2 j).2.2
    rw [hHN,hPoint] at hh
    have hi : I j ≤ ∑ j, I j := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ j)
    have hH : 0 ≤ H := ENNReal.toReal_nonneg
    change ‖e j‖ ≤ (256*(4 : ℝ)/ell^3)*(∑ j, I j)+H*I j at hh
    norm_num only [show (256 : ℝ)*4=1024 by norm_num] at hh
    dsimp only [E]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hi hH]
  have hD (j : Fin 4) : HasDerivAt (centroid (ν j)) (centroidRate (ν j) un s) s :=
    (hError.2.2 j).2.1
  have hy : HasDerivAt y (fun j => centroidRate (ν j) un s) s := hasDerivAt_pi.mpr hD
  have hJet : HasDerivAt y ((1 : ℝ) • field (y s)+(fun j => Vn s (y s j)+e j-(0 : Plane))) s := by
    apply hasDerivAt_pi.mpr
    intro j
    apply (hD j).congr_deriv
    rw [←(hD j).deriv]
    simp only [Pi.add_apply,one_smul,sub_zero,e,PrescribedExteriorTransport.sourcePointVelocity,
      field_eq_sum_erase]
    abel
  have hGrad := HierarchyNormalizedSourceConvexGradient.gradient_bound hq hL hScale hδ hδmax hnN strength hε
    hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht Z hcarrier hCenters
  obtain ⟨v,hv,hBound⟩ := hShape θ₀ p y s 1 (64*τ*Scales.h L^Scales.beta q) E
    (Vn s) e 0 _ hp hθ hξ hchart hGrad.2.2.1 hGrad.2.2.2.1
    (fun x hx => (hGrad.2.2.2.2.1 x hx).1) (fun x hx => (hGrad.2.2.2.2.1 x hx).2) hE hJet
  refine ⟨hVarI,hy,v,hv,?_⟩
  rw [←hchart] at hBound
  simp only [one_smul,abs_one,one_mul] at hBound
  have hE0 : 0 ≤ E := le_trans (norm_nonneg (e 0)) (hE 0)
  have hClock : 0 ≤ τ*Scales.h L^Scales.beta q :=
    mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  change ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
    (64*C₀)*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+E)
  calc
    _ ≤ C₀*(‖p.2.2‖^2+64*τ*Scales.h L^Scales.beta q+E) := hBound
    _ ≤ _ := by nlinarith [mul_nonneg hC₀.le (sq_nonneg ‖p.2.2‖),mul_nonneg hC₀.le hE0]

end EulerLean.Patch.HierarchySourceShapeRateC1
