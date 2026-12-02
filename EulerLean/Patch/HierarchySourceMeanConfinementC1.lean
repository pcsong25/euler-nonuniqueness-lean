import EulerLean.Patch.HierarchySourceMeanVelocityC1
import EulerLean.Patch.HierarchySourceActionIntegralC1
import EulerLean.Patch.TransportedCanonicalReference

/-!
# Actual original mean/reference displacement on a safe source interval

Source PDF p.34. SAME original canonical flow, initial source disks and
honest stopped carriers/chart/variance yield true arithmetic-mean jets.
Actual midpoint confinement and actual normalized Hessian/moment bounds
supply the numerical velocity error. The SAME all-label canonical
reference supplies its own jet and AC; genuine AC displacement then
retains the original physical clock and exact initial mean R_n.
No mean/reference ODE, current moment, speed, desired error or nonexit
is an input. Macro improvement and final one-L smallness are separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceMeanConfinementC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem offset_clock_eq (q L:ℝ) (n:ℕ):
    (Scales.h L^(Scales.beta q+2)*Scales.R L n^(1+7*Scales.alpha q))/Scales.tau q L n=
      (Scales.h L^(2*Scales.beta q)*Scales.R L n^(6*Scales.alpha q))*Scales.R L n:=by
  rw [Scales.tau_eq_exp]
  simp only [Scales.h,Scales.R,div_eq_mul_inv,←Real.exp_neg]
  simp_rw [←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold Scales.beta
  ring

/-- Actual source mean and SAME reference have the stated CLOSED displacement. -/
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
    :
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (_hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (A0 U0 V0 θ0 : ℝ)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration A0 U0 V0 θ0 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ n)) 0 T ∧
      AbsolutelyContinuousOnInterval Z 0 T ∧
      SourceMeanCenter.center (μ n) 0=(Scales.R L n:Plane) ∧
      ∀ t∈Icc (0:ℝ) T,
        ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤
          ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
            Scales.h L^Scales.beta q*Scales.R L n+
            33792*Cvar*(d/τ)*(Scales.eta q L n)^2)*t := by
  dsimp only
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Cχ:=HierarchySourceMidpointScaleC1.offsetConstant Cvar
  let K:=(136+8*Cχ)*Scales.h L^Scales.beta q*Scales.R L n+
    33792*Cvar*(d/τ)*(Scales.eta q L n)^2
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hS:0≤S:=div_nonneg hT.le hτ.le
  have hEnd:(0:ℝ)+τ*S=T:=by dsimp only [S];field_simp;ring
  have hε (j:Fin 4):|strength j|=1:=by fin_cases j <;> norm_num [strength]
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal 3) volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
  have hZ:ContinuousOn Z (Icc (0:ℝ) T):=hRef.1.continuous.continuousOn
  have hZAC:AbsolutelyContinuousOnInterval Z 0 T:=hRef.2.2.1
  have hZ0:Z 0=0:=hRef.2.1
  have hCent (j:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hc n hnN j) (hμ n hnN j)
  have hMeanAC:AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ n)) 0 T:=
    SourceMeanCenter.absolutelyContinuous_center (fun j=>(hCent j).2.1)
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hh1:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];linarith
  have hh3:(Scales.h L)^3≤1:=by
    simpa using pow_le_one₀ (Scales.h_pos L).le hh1 (n:=3)
  have hCχ:0≤Cχ:=(sq_nonneg _).trans (le_max_right _ _)
  have hPower:Scales.h L^(2*Scales.beta q)*Scales.R L n^(6*Scales.alpha q)≤Scales.h L^Scales.beta q:=by
    simpa only [show Scales.beta q+Scales.beta q=2*Scales.beta q by ring] using
      Scales.ExteriorClockCosts.h_power_radius_le (q:=q) hL0 (Scales.beta_pos hq).le
        (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  have hK:0≤K:=by
    have hh:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
    have hR:=Scales.R_pos L n
    dsimp only [K]
    positivity
  intro hcarrier hCenters hRadius hVariance A0 U0 V0 θ0 hDisk hSupp hChart
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN)
    Z hcarrier hCenters hRadius hVariance (Scales.R L n:Plane) A0 U0 V0 θ0 hDisk
  have hSpatial:=HierarchyNormalizedSourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
    0 S (by norm_num) hS hEnd.le
  have hInitial:=HierarchySourceInitialMidpoint.initial_centers hT.le (Scales.a_pos q L n) hflow
    (htr n hnN) (fun j=>(Scales.R L n:Plane)+d • CenteredGeometry.configuration A0 U0 V0 θ0 0 j) hDisk
  have hMean0:SourceMeanCenter.center (μ n) 0=(Scales.R L n:Plane):=by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑j,centers (μ n) j 0=_
    simp_rw [(hInitial _).2.2.2]
    rw [Finset.sum_add_distrib,←Finset.smul_sum]
    have hz:(∑j:Fin 4,CenteredGeometry.configuration A0 U0 V0 θ0 0 j)=0:=
      CenteredGeometry.points_sum _ _ _
    rw [hz,smul_zero,add_zero]
    norm_num
    ring
  have hRate (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      HasDerivAt (fun z=>SourceMeanCenter.center (μ n) z-Z z)
        (deriv (SourceMeanCenter.center (μ n)) t-canonicalVelocity (Ω t) (Z t)) t ∧
      ‖deriv (SourceMeanCenter.center (μ n)) t-canonicalVelocity (Ω t) (Z t)‖≤K:=by
    let s:=t/τ
    have hs:s∈Ioo (0:ℝ) S:=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hsC:=Ioo_subset_Icc_self hs
    have htC:=Ioo_subset_Icc_self ht
    have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hTimeP:time 0 (Scales.tau q L n) s=t:=hTime
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hchart⟩:=hChart s hsC
    have hBox:(A,U,V)∈smallSaddleBox:=by
      refine ⟨?_,?_,?_⟩ <;> constructor <;>
        linarith [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,(abs_le.mp hU).2,
          (abs_le.mp hV).1,(abs_le.mp hV).2]
    have hrec:=OffsetErrors.configuration_reconstruction (fun j=>centers ν j s)
    have hPointDiff (i j:Fin 4):centers ν i s-centers ν j s=
        CenteredGeometry.configuration A U V θ ξ i-CenteredGeometry.configuration A U V θ ξ j:=by
      have hi:=congrFun hrec i
      have hj:=congrFun hrec j
      rw [hchart] at hi hj
      change _+CenteredGeometry.configuration A U V θ ξ i=_ at hi
      change _+CenteredGeometry.configuration A U V θ ξ j=_ at hj
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    have hsep (i j:Fin 4) (hij:j≠i):(1/2:ℝ)≤‖centers ν i s-centers ν j s‖:=by
      rw [hPointDiff]
      exact (CenteredGeometry.source_box_geometry A U V θ ξ hA hU hV hξ).2.2 i j hij.symm
    have hSelected:=HierarchySourceMeanVelocityC1.bound hT hq hL hScale hδ hδmax hnN hS
      (by norm_num : (0:ℝ)≤0) hEnd.le hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
      s hs (Z t) (by simpa only [hTimeP] using hcarrier t htC)
      (by simpa only [hTimeP] using hCenters t htC) r (1/2) hr (by norm_num)
      (by norm_num at hrmax ⊢;exact hrmax) hMargin (hSupp s hsC) hsep ((A,U,V),(θ,ξ)) hBox hξ hchart
    rw [hTime] at hSelected
    have hOffset:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN)
      (by rw [hTime];exact htC) (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (by simpa only [hTime] using hcarrier t htC n hnN)
    have hXi:(CenteredChart.axesCLM (fun j=>centers ν j s)).2=ξ:=congrArg Prod.snd hchart
    have hXiNorm:‖ξ‖=‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖/d:=by
      rw [←hXi,hOffset.2.2.2.1,hTime]
    have hOffsetRate:‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖/τ≤
        Cχ*Scales.h L^Scales.beta q*Scales.R L n:=by
      calc
        _≤(Cχ*(Scales.h L^(Scales.beta q+2)*Scales.R L n^(1+7*Scales.alpha q)))/τ:=
          div_le_div_of_nonneg_right ((hMid t htC).1.trans_eq (by ring)) hτ.le
        _=Cχ*((Scales.h L^(2*Scales.beta q)*Scales.R L n^(6*Scales.alpha q))*Scales.R L n):=by
          rw [mul_div_assoc,offset_clock_eq]
        _≤_:=by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hPower (Scales.R_pos L n).le) hCχ
    have hp (j:Fin 4):=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr n hnN j t htC) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hm (j:Fin 4):=SourceProbabilityMoments.variance_and_twentyFourth hd
      ((Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t htC).1)
      (hcarrier t htC n hnN j) (hp j).2.1
    have hVar0:0≤∑j,variance (ν j s):=Finset.sum_nonneg fun j _=>by
      simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using (hm j).2.2.2.2.1
    have hVar:∑j,variance (ν j s)≤4*Cvar*(Scales.eta q L n)^2:=by
      have heq:(∑j,variance (ν j s))=d⁻¹^2*(∑j,variance (μ n j t)):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using (hm j).2.2.1
      rw [heq]
      calc
        _≤d⁻¹^2*(4*Cvar*(Scales.a q L n)^2):=
          mul_le_mul_of_nonneg_left (hVariance t htC) (sq_nonneg _)
        _=_:=by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
    have hH:SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s≤256:=
      ((hSpatial s hsC).2.2.2.2.2).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh3 (by norm_num : (0:ℝ)≤256))
    have hE:(1024/(1/2:ℝ)^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑j,variance (ν j s))≤33792*Cvar*(Scales.eta q L n)^2:=by
      norm_num only [show (1024:ℝ)/(1/2)^3=8192 by norm_num]
      calc
        _≤(8192+256)*(∑j,variance (ν j s)):=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hH) hVar0
        _≤(8192+256)*(4*Cvar*(Scales.eta q L n)^2):=
          mul_le_mul_of_nonneg_left hVar (by norm_num)
        _=_:=by ring
    have hInternal:(d/τ)*(8*‖ξ‖)≤8*Cχ*Scales.h L^Scales.beta q*Scales.R L n:=by
      rw [hXiNorm]
      have he:(d/τ)*(8*(‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖/d))=
          8*(‖HierarchySourceMidpointDynamicsC1.midpoint (μ n) t‖/τ):=by field_simp
      rw [he]
      exact (mul_le_mul_of_nonneg_left hOffsetRate (by norm_num)).trans_eq (by ring)
    refine ⟨(hSelected.2.1.differentiableAt.hasDerivAt).sub (hRef.2.2.2 t htC).1,?_⟩
    have hb:=hSelected.2.2.2
    change ‖deriv (SourceMeanCenter.center (μ n)) t-canonicalVelocity (Ω t) (Z t)‖≤_
    calc
      _≤136*Scales.h L^Scales.beta q*Scales.R L n+(d/τ)*(8*‖ξ‖+
        (1024/(1/2:ℝ)^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
          (∑j,variance (ν j s))):=hb
      _≤136*Scales.h L^Scales.beta q*Scales.R L n+
        (8*Cχ*Scales.h L^Scales.beta q*Scales.R L n+(d/τ)*(33792*Cvar*(Scales.eta q L n)^2)):=by
          rw [mul_add]
          exact add_le_add le_rfl (add_le_add hInternal
            (mul_le_mul_of_nonneg_left hE (div_pos hd hτ).le))
      _=K:=by dsimp only [K];ring
  refine ⟨hMeanAC,hZAC,hMean0,?_⟩
  intro t ht
  have hAC:AbsolutelyContinuousOnInterval (fun z=>SourceMeanCenter.center (μ n) z-Z z) 0 t:=
    (hMeanAC.sub hZAC).mono (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht.2)
  have hAE:∀ᵐ s∂((volume:Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun z=>SourceMeanCenter.center (μ n) z-Z z)
        (deriv (SourceMeanCenter.center (μ n)) s-canonicalVelocity (Ω s) (Z s)) s ∧
      ‖deriv (SourceMeanCenter.center (μ n)) s-canonicalVelocity (Ω s) (Z s)‖≤K:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hRate s ⟨hs.1,hs.2.trans_le ht.2⟩
  have hDisp:=Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 hK hAC hAE
  simpa only [hMean0,hZ0,sub_zero] using hDisp

end EulerLean.Patch.HierarchySourceMeanConfinementC1
