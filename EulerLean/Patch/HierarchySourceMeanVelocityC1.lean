import EulerLean.Patch.HierarchySourceShapeRateC1
import EulerLean.Patch.HierarchyReferenceVelocityDifference
import EulerLean.Patch.SourceMeanCenter
import EulerLean.Vortex.SourceArcFieldLipschitz

/-!
# Actual arithmetic source mean velocity relative to the SAME reference point

Source PDF p.34. Original transport derives physical/normalized centroid
jets and weighted velocity rows BEFORE the arithmetic mean identity.
The unsigned equal-weight internal mean is bounded linearly by the actual
midpoint offset; it is not confused with signed impulse cancellation.
Actual endpoint estimate136 controls the remote mean. The genuine
component averaging errors are bounded by the actual variance/Hessian
expression. No mean speed, desired jet, frame velocity or nonexit is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceMeanVelocityC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

private theorem mean_eq (v : Fin 4→Plane) :
    (Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,v i=SourceRigidResidual.mean v := by
  norm_num only [Fintype.card_fin,Fin.sum_univ_four,SourceRigidResidual.mean,Vortex.centroid,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
  push_cast
  ring

/-- Genuine original mean jets and the exact selected physical error bound. -/
theorem bound :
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
      ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      let t:=time tin τ s
      let E:=(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑j,CorrectedEnergyStatic.variance (ν j s))
      (∀i,Integrable (fun x:Plane=>μ n i t x • canonicalVelocity (Ω t) x) volume ∧
        Integrable (fun x:Plane=>ν i s x • un s x) volume ∧
        Integrable (fun x:Plane=>ν i s x*‖x-centers ν i s‖^2) volume) ∧
      HasDerivAt (SourceMeanCenter.center (μ n))
        ((Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,centroidRate (μ n i) (fun z=>canonicalVelocity (Ω z)) t) t ∧
      HasDerivAt (SourceMeanCenter.center ν)
        ((Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,centroidRate (ν i) un s) s ∧
      ‖deriv (SourceMeanCenter.center (μ n)) t-canonicalVelocity (Ω t) Z‖≤
        136*Scales.h L^Scales.beta q*Scales.R L n+(d/τ)*(8*‖p.2.2‖+E) := by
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
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep p hp hξ hchart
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
  let t:=time tin τ s
  let cp:=SourceMeanCenter.center (μ n)
  let cn:=SourceMeanCenter.center ν
  let w:Plane:=(τ/d) • canonicalVelocity (Ω t) Z
  let K:ℝ:=(τ/d)*(136*Scales.h L^Scales.beta q*Scales.R L n)
  have hPhys (i:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN i) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hc n hnN i) (hμ n hnN i)
  have htI:t∈Ioo (0:ℝ) T:=by
    dsimp only [t,time]
    constructor
    · exact lt_of_lt_of_le (mul_pos hτ hs.1) (le_add_of_nonneg_left htin)
    · have hh:=mul_lt_mul_of_pos_left hs.2 hτ
      linarith only [hh,hEnd]
  have hPM : HasDerivAt cp ((Fintype.card (Fin 4):ℝ)⁻¹ •
      ∑i,centroidRate (μ n i) (fun z=>canonicalVelocity (Ω z)) t) t:=
    SourceMeanCenter.hasDerivAt_mean (fun i=>(hPhys i).2.2.2.1 t htI)
  have hNM : HasDerivAt cn ((Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,centroidRate (ν i) un s) s:=
    SourceMeanCenter.hasDerivAt_mean hD
  have hRates (i:Fin 4) : centroidRate (ν i) un s=(τ/d) •
      centroidRate (μ n i) (fun z=>canonicalVelocity (Ω z)) t:=
    (SourceCentroidRateScaling.rate hd tin τ s (μ n i)
      (fun z=>canonicalVelocity (Ω z)) ((hPhys i).2.2.1 t ht)).2
  have hMeanScale : deriv cn s=(τ/d) • deriv cp t:=by
    rw [hNM.deriv,hPM.deriv]
    simp_rw [hRates]
    rw [←Finset.smul_sum,smul_smul,smul_smul,mul_comm]
  have hReference (i:Fin 4) : ‖Vn s (y s i)-w‖≤K:=by
    have hcScaled: d • centers ν i s=centers (μ n) i t:=by
      have hcN:=(HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀
        htr hTop tin s ht Z δ (hcarrier n hnN) i).2.2
      rw [hcN]
      change d • (d⁻¹ • centers (μ n) i t)=_
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    have hMacro:=HierarchyReferenceVelocityDifference.transported_bound hq hL hScale hδ.le hδmax hnN
      strength hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass t ht Z (centers (μ n) i t)
      hcarrier (Metric.closedBall_subset_closedBall (by nlinarith [mul_nonneg hδ.le (Scales.R_pos L n).le]) (hCenters i))
    have hVn : Vn s (y s i)=(τ/d) • Vp t (centers (μ n) i t):=by
      rw [←hW]
      change (τ/d) • Vp (time tin τ s) (d • centers ν i s)=_
      rw [hcScaled]
    rw [hVn,show w=(τ/d) • canonicalVelocity (Ω t) Z from rfl,←smul_sub,norm_smul,
      Real.norm_of_nonneg (div_pos hτ hd).le]
    exact mul_le_mul_of_nonneg_left hMacro.2.2 (div_pos hτ hd).le
  have hMeanPoint : ‖SourceRigidResidual.mean (field (y s))‖≤8*‖p.2.2‖:=
    OffsetErrors.source_box_centroid_velocity_le_at_state p (y s) hp hξ hchart
  have hNear : ‖(fun i=>Vn s (y s i)+e i)-(fun _:Fin 4=>w)‖≤K+E:=by
    apply (pi_norm_le_iff_of_nonneg (by
      have he:=hE 0
      have hk:0≤K:=by
        dsimp only [K]
        exact mul_nonneg (div_pos hτ hd).le (mul_nonneg
          (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (Scales.R_pos L n).le)
      linarith only [he,norm_nonneg (e 0),hk])).mpr
    intro i
    change ‖Vn s (y s i)+e i-w‖≤K+E
    rw [show Vn s (y s i)+e i-w=(Vn s (y s i)-w)+e i by abel]
    exact (norm_add_le _ _).trans (add_le_add (hReference i) (hE i))
  have hConst : SourceRigidResidual.mean (fun _:Fin 4=>w)=w:=by
    simp only [SourceRigidResidual.mean,Vortex.centroid]
    ring
  have hMeanNear:‖SourceRigidResidual.mean (fun i=>Vn s (y s i)+e i)-w‖≤K+E:=by
    simpa only [hConst] using
      (SourceArcFieldLipschitz.mean_difference_bound (fun i=>Vn s (y s i)+e i) (fun _:Fin 4=>w)).trans hNear
  have hMeanEq : deriv cn s=SourceRigidResidual.mean (field (y s))+
      SourceRigidResidual.mean (fun i=>Vn s (y s i)+e i):=by
    rw [hNM.deriv,mean_eq]
    have hRate (i:Fin 4) : centroidRate (ν i) un s=field (y s) i+(Vn s (y s i)+e i):=by
      rw [←(hD i).deriv]
      simp only [e,PrescribedExteriorTransport.sourcePointVelocity,field_eq_sum_erase,y]
      rw [←add_assoc,←add_sub_assoc,add_sub_cancel_left]
    simp_rw [hRate]
    simp only [SourceRigidResidual.mean,Vortex.centroid]
    ring
  have hNBound : ‖deriv cn s-w‖≤8*‖p.2.2‖+K+E:=by
    rw [hMeanEq,add_sub_assoc]
    exact (norm_add_le _ _).trans ((add_le_add hMeanPoint hMeanNear).trans_eq (by ring))
  rw [hMeanScale,show w=(τ/d) • canonicalVelocity (Ω t) Z from rfl,←smul_sub,norm_smul,
    Real.norm_of_nonneg (div_pos hτ hd).le] at hNBound
  have hCancel:(d/τ)*(τ/d)=1:=by field_simp
  have hFinal:=mul_le_mul_of_nonneg_left hNBound (div_pos hd hτ).le
  rw [←mul_assoc,hCancel,one_mul] at hFinal
  refine ⟨fun i=>⟨(hPhys i).2.2.1 t ht,(hError.2.2 i).1,hVarI i⟩,hPM,hNM,?_⟩
  have hkCancel:(d/τ)*K=136*Scales.h L^Scales.beta q*Scales.R L n:=by
    dsimp only [K]
    rw [←mul_assoc,hCancel,one_mul]
  calc
    _≤(d/τ)*(8*‖p.2.2‖+K+E):=hFinal
    _=(d/τ)*K+(d/τ)*(8*‖p.2.2‖+E):=by ring
    _=136*Scales.h L^Scales.beta q*Scales.R L n+(d/τ)*(8*‖p.2.2‖+E):=by rw [hkCancel]

end EulerLean.Patch.HierarchySourceMeanVelocityC1
