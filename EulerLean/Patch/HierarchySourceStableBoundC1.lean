import EulerLean.Patch.HierarchySourceShapeDynamicsC1
import EulerLean.Patch.HierarchySourceActionIntegralC1
import EulerLean.Vortex.SourceSaddleRateLowerBound
import EulerLean.Foundation.StableACBarrierBound

/-!
# Actual source stable coordinate and shared scalar residual budget

Source PDF pp.21,33--34,(4.6)--(4.7). SAME original canonical-total/tag
flow and INITIAL signed partition produce actual normalized A/U/V AC
and TRUE scalar jets. The original zero-stable-coordinate disks give
U(0)=Uinit and V(0)=0 AFTER genuine physical/normalized first integrals
and actual centroid/coordinate identities. No coordinate jet/AC/initial
stable value, phase continuity or rate/error certificate is supplied.

Actual midpoint confinement, true literal normalized Hessian finiteness
and original physical variance scaling derive ONE numerical SUM residual
bound before comparison. Its coefficient is fixed before all scales,
cutoffs, phases and histories, depending only on the fixed Cvar and the
proved universal chart coefficient. It is also exposed for the unstable
coordinate consumer, so the source arithmetic need not be duplicated.

On the EXACT source box, the actual saddle coefficient is >=3/2 and
therefore >=lambda/2; the genuine AC barrier with damping>=1 gives the
ALL-closed stable cap CV*(tau*h^beta+eta_n²). Actual absolute-value L1
precedes prefix integration. The normalized prefix cost is exactly
CV*(h^beta+eta_n²/tau)*(tau*sigma). Original physical clock, negative
stable sign and SAME density histories are retained. Honest WHOLE stopped
chart/core carriers, radius2d and PHYSICAL variance control remain inputs;
no future confinement, supplied budget, Pe or stopped-history construction
is inferred. No endpoint derivative is assigned.
-/

set_option autoImplicit false

noncomputable section
namespace EulerLean.Patch.HierarchySourceStableBoundC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

def shapeConstant : ℝ := Classical.choose HierarchySourceShapeDynamicsC1.exists_bound

def stableConstant (Cvar : ℝ) : ℝ := shapeConstant*
  (HierarchySourceMidpointScaleC1.offsetConstant Cvar+1+4*Cvar*(8192+256))

private theorem shape_pos : 0 < shapeConstant :=
  (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1

private theorem offset_nonneg (Cvar : ℝ) : 0 ≤ HierarchySourceMidpointScaleC1.offsetConstant Cvar :=
  (sq_nonneg _).trans (le_max_right _ _)

theorem bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    U 0=Uinit ∧ V 0=0 ∧
      AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
      AbsolutelyContinuousOnInterval V 0 S ∧ Integrable (fun s => |V s|) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ s ∈ Ioo (0 : ℝ) S,
        |deriv A s|+|deriv U s-coordinateRate (A s,U s,V s)*U s|+
          |deriv V s+coordinateRate (A s,U s,V s)*V s| ≤
          stableConstant Cvar*(τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)) ∧
      (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤
        stableConstant Cvar*(τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, |V (t/τ)| ≤
        stableConstant Cvar*(τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)) ∧
      ∀ σ ∈ Icc (0 : ℝ) S,
        (∫ s in 0..σ, |V s|) ≤
          stableConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hS : 0 ≤ S := div_nonneg hT.le hτ.le
  have hEnd : (0 : ℝ)+τ*S=T := by dsimp only [S];field_simp;ring
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time 0 τ s ∈ Icc (0 : ℝ) T := by
    change 0 ≤ 0+τ*s ∧ 0+τ*s ≤ T
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1)
    · linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]
  have hε (j : Fin 4) : |strength j|=1 := by fin_cases j <;> norm_num [strength]
  have hMid := HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVariance C 1 Uinit 0 θinit hDisk
  have hSpatial := HierarchyNormalizedSourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
    0 S (by norm_num) hS hEnd.le
  have hL0 : 0 ≤ L := (Scales.L_pos_of_log_eight_le hL).le
  have hh1 : Scales.h L ≤ 1 := by rw [Scales.h,Real.exp_le_one_iff];linarith
  have hh3 : (Scales.h L)^3 ≤ 1 := by simpa using pow_le_one₀ (Scales.h_pos L).le hh1 (n := 3)
  have hPower : Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q) ≤
      Scales.h L^Scales.beta q := by
    rw [show 3*Scales.beta q=Scales.beta q+2*Scales.beta q by ring]
    exact Scales.ExteriorClockCosts.h_power_radius_le hL0
      (mul_nonneg (by norm_num) (Scales.beta_pos hq).le)
      (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hBox (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : (A s,U s,V s) ∈ smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp (hA s hs)).1,(abs_le.mp (hA s hs)).2,
        (abs_le.mp (hU s hs)).1,(abs_le.mp (hU s hs)).2,
        (abs_le.mp (hV s hs)).1,(abs_le.mp (hV s hs)).2]
  have hDynamics := (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).2
    hT hq hL hScale hδ hδmax hnN hS (by norm_num : (0:ℝ)≤0) hEnd.le hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ A U V θ ξ hA hU hV hξ hchart
  have hVAC : AbsolutelyContinuousOnInterval V 0 S := hDynamics.2.2.1
  have hInitial : U 0=Uinit ∧ V 0=0 := by
    have ht0 : time 0 τ 0 ∈ Icc (0 : ℝ) T := by simpa only [time,mul_zero,add_zero] using (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)
    have hm := SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN) ht0
      (fun _ => Z 0+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (by simpa only [time,mul_zero,add_zero] using hcarrier 0 ⟨le_rfl,hT.le⟩ n hnN)
    have hi := HierarchySourceInitialMidpoint.initial_centers hT.le (Scales.a_pos q L n) hflow (htr n hnN)
      (fun j => C+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 j) hDisk
    have hC (j : Fin 4) : centers ν j 0=d⁻¹ • (C+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 j) := by
      have hh := (hm.1 j).2.2
      simpa only [time,mul_zero,add_zero,(hi j).2.2.2] using hh
    have hhalf (a b : Plane) : (d⁻¹ • (C+d • a)-d⁻¹ • (C+d • b))/(2 : Plane)=(a-b)/(2 : Plane) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hd.ne',one_smul,one_smul,add_sub_add_left_eq_sub]
    have hAxes : (CenteredChart.axesCLM (fun j => centers ν j 0)).1=Reconstruction.fromSaddle 1 Uinit 0 θinit := by
      change ((centers ν 0 0-centers ν 1 0)/(2 : Plane),(centers ν 2 0-centers ν 3 0)/(2 : Plane))=_
      simp_rw [hC]
      rw [hhalf,hhalf]
      simp only [CenteredGeometry.configuration]
      rw [CenteredGeometry.points_positive_half_separation,CenteredGeometry.points_negative_half_separation]
    have hCoord := (SourceShapePathRegularity.coordinates_eq ((A 0,U 0,V 0),(θ 0,ξ 0))
      (hBox 0 ⟨le_rfl,hS⟩) (hchart 0 ⟨le_rfl,hS⟩))
    rw [hAxes] at hCoord
    have hOrig : ActualSaddle.U (Reconstruction.fromSaddle 1 Uinit 0 θinit).1
        (Reconstruction.fromSaddle 1 Uinit 0 θinit).2=Uinit ∧
        ActualSaddle.V (Reconstruction.fromSaddle 1 Uinit 0 θinit).1
          (Reconstruction.fromSaddle 1 Uinit 0 θinit).2=0 := by
      have hp : (1,Uinit,(0:ℝ)) ∈ smallSaddleBox := by
        refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith [(abs_le.mp hUinit).1,(abs_le.mp hUinit).2]
      exact (SourceShapePathRegularity.coordinates_eq ((1,Uinit,0),(θinit,(0:Plane))) hp rfl).2
    exact ⟨hCoord.2.1.symm.trans hOrig.1,hCoord.2.2.symm.trans hOrig.2⟩
  let K := stableConstant Cvar*(τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)
  have hRate (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) :
      |deriv A s|+|deriv U s-coordinateRate (A s,U s,V s)*U s|+
        |deriv V s+coordinateRate (A s,U s,V s)*V s| ≤ K := by
    have hsC := Ioo_subset_Icc_self hs
    have ht := hTime s hsC
    have hrec := OffsetErrors.configuration_reconstruction (fun j => centers ν j s)
    have hPointDiff (i j : Fin 4) : centers ν i s-centers ν j s=
        CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) i-
        CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) j := by
      have hi := congrFun hrec i
      have hj := congrFun hrec j
      rw [hchart s hsC] at hi hj
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    have hsep (i j : Fin 4) (hij : j ≠ i) : (1/2 : ℝ) ≤ ‖centers ν i s-centers ν j s‖ := by
      rw [hPointDiff]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hA s hsC) (hU s hsC) (hV s hsC) (hξ s hsC)).2.2 i j hij.symm
    obtain ⟨AD,UD,VD,hAD,hUD,hVD,hBound⟩ := hDynamics.2.2.2 s hs (Z (time 0 τ s)) (hcarrier _ ht) (hCenters _ ht)
      r (1/2) hr (by norm_num) (by norm_num at hrmax ⊢;exact hrmax) hMargin (hSupp s hsC) hsep
    have hErr : |deriv A s|+|deriv U s-coordinateRate (A s,U s,V s)*U s|+
        |deriv V s+coordinateRate (A s,U s,V s)*V s| ≤
        shapeConstant*(‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*(∑ j,variance (ν j s))) := by
      rw [hAD.deriv,hUD.deriv,hVD.deriv]
      norm_num only [show (1024:ℝ)/(1/2)^3=8192 by norm_num] at hBound
      exact hBound
    have hOffset := SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN) ht
      (fun _ => Z (time 0 τ s)+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n) (hcarrier _ ht n hnN)
    have hXi : ξ s=(CenteredChart.axesCLM (fun j => centers ν j s)).2 := (congrArg Prod.snd (hchart s hsC)).symm
    have hXiRate : ‖ξ s‖^2/τ ≤ HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^Scales.beta q := by
      rw [hXi,hOffset.2.2.2.1]
      exact ((hMid _ ht).2.2).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPower (offset_nonneg Cvar))
    have hXi2 : ‖ξ s‖^2 ≤ HierarchySourceMidpointScaleC1.offsetConstant Cvar*(τ*Scales.h L^Scales.beta q) :=
      ((div_le_iff₀ hτ).mp hXiRate).trans_eq (by ring)
    have hp (j : Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hm (j : Fin 4) := SourceProbabilityMoments.variance_and_twentyFourth hd
      ((Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ ht).1)
      (hcarrier _ ht n hnN j) (hp j).2.1
    have hVar0 : 0 ≤ ∑ j,variance (ν j s) := Finset.sum_nonneg fun j _ => (hm j).2.2.2.2.1
    have hVar : ∑ j,variance (ν j s) ≤ 4*Cvar*(Scales.eta q L n)^2 := by
      have heq : (∑ j,variance (ν j s))=d⁻¹^2*(∑ j,variance (μ n j (time 0 τ s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (hm j).2.2.1
      rw [heq]
      calc
        _ ≤ d⁻¹^2*(4*Cvar*(Scales.a q L n)^2) :=
          mul_le_mul_of_nonneg_left (hVariance _ ht) (sq_nonneg _)
        _ = _ := by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
    have hH : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s ≤ 256 :=
      ((hSpatial s hsC).2.2.2.2.2).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh3 (by norm_num : (0:ℝ)≤256))
    have hVE : (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,variance (ν j s)) ≤ (4*Cvar*(8192+256))*(Scales.eta q L n)^2 := by
      calc
        _ ≤ (8192+256)*(∑ j,variance (ν j s)) := mul_le_mul_of_nonneg_right (add_le_add le_rfl hH) hVar0
        _ ≤ (8192+256)*(4*Cvar*(Scales.eta q L n)^2) := mul_le_mul_of_nonneg_left hVar (by norm_num)
        _ = _ := by ring
    have hX0 : 0 ≤ τ*Scales.h L^Scales.beta q := mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    have hEta0 : 0 ≤ (Scales.eta q L n)^2 := sq_nonneg _
    have hOffset0 := offset_nonneg Cvar
    have hD0 : 0 ≤ 4*Cvar*(8192+256) := by positivity
    calc
      _ ≤ shapeConstant*(‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*(∑ j,variance (ν j s))) := hErr
      _ ≤ shapeConstant*((HierarchySourceMidpointScaleC1.offsetConstant Cvar+1)*(τ*Scales.h L^Scales.beta q)+
          (4*Cvar*(8192+256))*(Scales.eta q L n)^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hXi2,hVE]) shape_pos.le
      _ ≤ shapeConstant*((HierarchySourceMidpointScaleC1.offsetConstant Cvar+1+4*Cvar*(8192+256))*
          (τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)) := by
        apply mul_le_mul_of_nonneg_left _ shape_pos.le
        nlinarith [mul_nonneg hD0 hX0,
          mul_nonneg (by linarith : 0 ≤ HierarchySourceMidpointScaleC1.offsetConstant Cvar+1) hEta0]
      _ = K := by dsimp only [K,stableConstant];ring
  have hK0 : 0 ≤ K := by
    have hC0 : 0 ≤ stableConstant Cvar := by
      dsimp only [stableConstant]
      have hh := offset_nonneg Cvar
      exact mul_nonneg shape_pos.le (by positivity)
    exact mul_nonneg hC0 (add_nonneg (mul_nonneg hτ.le
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (sq_nonneg _))
  have hVRate (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) :
      |deriv V s+coordinateRate (A s,U s,V s)*V s| ≤ K :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hRate s hs)
  have hStable := StableACBarrierBound.abs_le hS hVAC (by norm_num : (0:ℝ)<1) hK0 hInitial.2
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs => hVRate s hs))
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs => by
      have hh := SourceSaddleRateLowerBound.three_halves_le (A s) (U s) (V s)
        (hA s (Ioo_subset_Icc_self hs)) (hU s (Ioo_subset_Icc_self hs)) (hV s (Ioo_subset_Icc_self hs))
      linarith))
  have hCap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : |V s| ≤ K := by simpa only [div_one] using hStable s hs
  have hVI : Integrable (fun s => |V s|) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    (hVAC.continuousOn.mono Icc_subset_uIcc).abs.integrableOn_compact isCompact_Icc
  refine ⟨hInitial.1,hInitial.2,hDynamics.1,hDynamics.2.1,hVAC,hVI,hRate,hCap,?_,?_⟩
  · intro t ht
    exact hCap (t/τ) ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  · intro σ hσ
    have hSub : uIcc (0 : ℝ) σ ⊆ uIcc (0 : ℝ) S := by
      rw [uIcc_of_le hσ.1,uIcc_of_le hS]
      exact Icc_subset_Icc le_rfl hσ.2
    have hAE : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 σ)), |V s| ≤ K :=
      (ae_restrict_mem measurableSet_Icc).mono (fun s hs => hCap s ⟨hs.1,hs.2.trans hσ.2⟩)
    have hi := intervalIntegral.integral_mono_ae_restrict hσ.1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hVI).mono_set hSub)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume 0 σ) hAE
    have hh : (∫ s in 0..σ, |V s|) ≤ K*σ := by
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm σ K] using hi
    apply hh.trans_eq
    change K*σ=stableConstant Cvar*(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ)
    dsimp only [K]
    field_simp [hτ.ne']

end EulerLean.Patch.HierarchySourceStableBoundC1
