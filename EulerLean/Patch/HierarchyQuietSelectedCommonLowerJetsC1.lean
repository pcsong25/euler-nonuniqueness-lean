import EulerLean.Patch.HierarchyQuietSelectedPrefixLowerFieldC1
import EulerLean.Patch.HierarchySourceFullParameterJetC1
import EulerLean.Patch.HierarchyAlignedCenterRebase

/-! One selected-family extension: all common lower receivers and genuine
parameter jets on the SAME physical-zero phase and graph witnesses. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCommonLowerJetsC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

/-- OUTPUT only: the actual finite lower-n group at the observed mean j. -/
def RawCommonReceiverData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:ℕ,j≤n→∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
    let r:=fun k:Fin n=>max (Scales.R L j) (Scales.R L k)
    let b:=fun h k l=>center (μ h k l t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let m:=fun h=>Vortex.centroid
      (center (density d 1 (μ h j 0 t))) (center (density d 1 (μ h j 1 t)))
      (center (density d 1 (μ h j 2 t))) (center (density d 1 (μ h j 3 t)))
    let Cc:=fun k:ℕ=>‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖
    let Dy:=fun k l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 k l‖
    let D:=fun (k:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L k)) 1
      (coefficients (weight (κ/4) 1)
        (G k l 0 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)-
         G k l 1 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)))
    let B:=τ*(∑k∈K,(Scales.Gamma q L k/(r k)^2)*
      (512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
       67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)))
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h j i) ∧
    (∀h,m h=d⁻¹ • c h j) ∧
    time 0 τ (t/τ)=t ∧
    (∀h,F h 0=0) ∧
    (∀h z,z∈Metric.closedBall (0:Plane) 2→
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤32*τ*Scales.h L^Scales.beta q) ∧
    (∀z∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (F 0-F 1) z ∧
      ‖fderiv ℝ (F 0-F 1) z‖≤B) ∧
    (n=0→B=0 ∧ ∀h,F h=0)

private theorem gaussian_mass {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (n:ℕ):
    (∑k:Fin n,Scales.Gamma q L k/(Scales.R L k)^2)≤2*Scales.h L^Scales.beta q:=by
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hr:0<Scales.nu q-2:=sub_pos.mpr (Scales.two_lt_nu hq)
  have hDecay:Real.log 2≤L*(Scales.nu q-2):=by
    rw [Scales.nu_sub_two hq]
    nlinarith only [hScale]
  have hs:=Scales.ExteriorHierarchySums.radius_power_sum_le hL0 hr hDecay 0 n
  have hR0:Scales.R L 0^(Scales.nu q-2)=1:=by simp [Scales.R]
  simp only [Nat.zero_add,hR0,mul_one] at hs
  calc
    _=Scales.h L^Scales.beta q*(∑k∈Finset.range n,Scales.R L k^(Scales.nu q-2)):=by
      rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L k 2)
    _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    _=2*Scales.h L^Scales.beta q:=mul_comm _ _

private theorem raw_from_donors
    {q L T δ κ Λ J R M C τStar:ℝ} {hκ:0<κ}
    {H:Fin 2→ℝ} {N:Fin 2→ℕ} {n:ℕ}
    (hTH:∀h,T≤H h) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hMargin:Scales.h L/2≤δ) (hnN:∀h,n≤N h)
    (hη:∀k:Fin n,Scales.eta q L k≤1) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h k,k≤N h→∀i,Flow.ExactTransportOn (H h) (μ h k i) (μ0 h k i) (X h))
    (h1:∀h k,k≤N h→∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h k,k≤N h→∀i,MemLp (μ0 h k i) ⊤ volume)
    (hpos:∀h k,k≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)
    (hmass:∀h k,k≤N h→∀i,(∫x:Plane,μ0 h k i x)=1)
    (hcarrier:∀h t,t∈Icc (0:ℝ) T→∀k,k≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hDonor:∀(k:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ)
      (J:=J) (R:=R) (M:=M) (C:=C) (τStar:=τStar) hκ N ε μ k l (G k l)):
    RawCommonReceiverData q L T κ Λ τStar ε μ n G:=by
  classical
  dsimp only [RawCommonReceiverData]
  intro j hj t ht hClock
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
  let r:=fun k:Fin n=>max (Scales.R L j) (Scales.R L k)
  let b:=fun h k l=>center (μ h k l t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let m:=fun h=>Vortex.centroid
    (center (density d 1 (μ h j 0 t))) (center (density d 1 (μ h j 1 t)))
    (center (density d 1 (μ h j 2 t))) (center (density d 1 (μ h j 3 t)))
  let Cc:=fun k:ℕ=>‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖
  let Dy:=fun k l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 k l‖
  let D:=fun (k:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L k)) 1
    (coefficients (weight (κ/4) 1)
      (G k l 0 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)-
       G k l 1 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)))
  let B:=τ*(∑k∈K,(Scales.Gamma q L k/(r k)^2)*
    (512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
     67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)))
  let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
  let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
  let V:=fun h (k:Fin n) l=>canonicalVelocity (fun y=>(Scales.Gamma q L k*ε l)*μ h k l t y)
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hr (k:Fin n):0<r k:=(Scales.R_pos L k).trans_le (le_max_right _ _)
  have htH:∀h,t∈Icc (0:ℝ) (H h):=fun h=>⟨ht.1,ht.2.trans (hTH h)⟩
  have hkN (h:Fin 2) (k:Fin n):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hjN (h:Fin 2):j≤N h:=hj.trans (hnN h)
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ hδmax hMargin
    hflow μ μ0 htr h1 hTop hpos hmass t htH
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t)
    (fun h k hk l=>hcarrier h t ht k hk l)
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun y:Plane=>μ h j i t y • y) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h j i t) y • y) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h j i:=
    SourceProbabilityMoments.centroid hd (hGeometry.1 h j (hjN h) i).2.1
      (hcarrier h t ht j (hjN h) i)
  have hFar (k:Fin n):4*Scales.a q L k≤r k/2:=by
    have ha:Scales.a q L k≤Scales.d q L k:=
      (mul_le_mul_of_nonneg_left (hη k) (Scales.d_pos q L k).le).trans_eq (mul_one _)
    have hdk:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
      (Scales.L_pos_of_log_eight_le hL).le k
    have hh:=mul_le_mul_of_nonneg_right (Scales.exp_neg_L_le_one_eighth hL) (Scales.R_pos L k).le
    have hh':Scales.h L*Scales.R L k≤Scales.R L k/8:=hh.trans_eq (by ring)
    calc
      _≤4*(Scales.R L k/8):=mul_le_mul_of_nonneg_left (ha.trans (hdk.trans hh')) (by norm_num)
      _=Scales.R L k/2:=by ring
      _≤r k/2:=div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  have hPosition (k:Fin n) (l:Fin 4) (z:Plane):
      ‖(c 0 j+d • z-b 0 k l)-(c 1 j+d • z-b 1 k l)‖≤
        r k*(Cc k+Cc j)+Scales.d q L k*Dy k l:=by
    have hkpos:=HierarchyAlignedPositions.position_difference q L b n k l
    rw [add_assoc] at hkpos
    have hcj:HierarchyAlignedPositions.centerDifference b j=HierarchyAlignedPositions.centerDifference b n+
        Scales.R L j • HierarchyAlignedPositions.alignedCenterDifference L b n j:=by
      simp only [HierarchyAlignedPositions.alignedCenterDifference,smul_sub,smul_smul,
        mul_inv_cancel₀ (Scales.R_pos L j).ne',one_smul]
      abel
    have he:(c 0 j+d • z-b 0 k l)-(c 1 j+d • z-b 1 k l)=
        Scales.R L j • HierarchyAlignedPositions.alignedCenterDifference L b n j-
        (Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L b n k+
          Scales.d q L k • (HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
            HierarchyAlignedPositions.normalizedPosition q L b 1 k l)):=by
      rw [add_sub_right_comm (c 0 j) (d • z) (b 0 k l),
        add_sub_right_comm (c 1 j) (d • z) (b 1 k l),add_sub_add_right_eq_sub,sub_sub_sub_comm]
      change HierarchyAlignedPositions.centerDifference b j-_= _
      rw [hcj,hkpos,add_sub_add_left_eq_sub]
    rw [he]
    have hn:‖Scales.R L j • HierarchyAlignedPositions.alignedCenterDifference L b n j-
        (Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L b n k+
          Scales.d q L k • (HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
            HierarchyAlignedPositions.normalizedPosition q L b 1 k l))‖≤
        Scales.R L j*Cc j+(Scales.R L k*Cc k+Scales.d q L k*Dy k l):=
      (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq (by
        simp only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L j).le,
          Real.norm_of_nonneg (Scales.R_pos L k).le,Real.norm_of_nonneg (Scales.d_pos q L k).le,Cc,Dy]))
    exact hn.trans (by
      have h1:=mul_le_mul_of_nonneg_right (le_max_left (Scales.R L j) (Scales.R L k))
        (norm_nonneg (HierarchyAlignedPositions.alignedCenterDifference L b n j))
      have h2:=mul_le_mul_of_nonneg_right (le_max_right (Scales.R L j) (Scales.R L k))
        (norm_nonneg (HierarchyAlignedPositions.alignedCenterDifference L b n k))
      dsimp only [r,Cc] at *
      nlinarith only [h1,h2])
  have hBallPoint (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      c h j+d • z∈Metric.closedBall (c h j) (2*d):=by
    have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    simp only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hz' hd.le).trans_eq (mul_comm _ _)
  have hGap (k:Fin n) (hk:k∈K) (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      (∀l:Fin 4,r k/2≤‖c h j+d • z-b h k l‖) ∧
      (∀l:Fin 4,∀ᵐy∂(volume:Measure Plane),μ h k l t y≠0→ r k/2≤‖c h j+d • z-y‖):=by
    have hkj:(k:ℕ)≠j:=(Finset.mem_filter.mp hk).2
    exact hGeometry.2.2 j k hkj.symm hjN (fun h=>hkN h k) h
      (c h j+d • z) (hBallPoint h z hz)
  have hJet (k:Fin n) (hk:k∈K) (l:Fin 4) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (V 0 k l) (c 0 j+d • z) ∧
      DifferentiableAt ℝ (V 1 k l) (c 1 j+d • z) ∧
      ‖fderiv ℝ (V 0 k l) (c 0 j+d • z)-fderiv ℝ (V 1 k l) (c 1 j+d • z)‖≤
        Scales.Gamma q L k*((16/(r k/2)^3)*(r k*(Cc k+Cc j)+Scales.d q L k*Dy k l)+
          (4224*(Scales.a q L k)^2/(r k/2)^4)*D k l):=by
    have hτk:=Scales.tau_pos q L k
    have hs:t/Scales.tau q L k∈Icc (0:ℝ) (min (T/Scales.tau q L k) τStar):=
      ⟨div_nonneg ht.1 hτk.le,le_min (div_le_div_of_nonneg_right ht.2 hτk.le) (hClock k)⟩
    have hp:=(hDonor k l).2.2.2.2 ⟨t/Scales.tau q L k,hs⟩ (r k/2)
      (half_pos (hr k)) (hFar k) (c 0 j+d • z) (c 1 j+d • z)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτk.ne'] using (hGap k hk 0 z hz).1 l)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτk.ne'] using (hGap k hk 1 z hz).1 l)
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτk.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,hF,hK,_,_,_,hDiff,_⟩
    refine ⟨hF,hK,?_⟩
    change ‖fderiv ℝ (V 0 k l) (c 0 j+d • z)-fderiv ℝ (V 1 k l) (c 1 j+d • z)‖≤_ at hDiff
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε l,mul_one] at hDiff
    exact hDiff.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hPosition k l z) (div_nonneg (by norm_num) (pow_nonneg (half_pos (hr k)).le 3))) le_rfl)
      (Scales.Gamma_pos q L k).le)
  have hAbsolute (h:Fin 2) (k:Fin n) (hk:k∈K) (l:Fin 4) (z:Plane)
      (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (V h k l) (c h j+d • z)‖≤4*Scales.Gamma q L k/(r k)^2:=by
    have hp:=hGeometry.1 h k (hkN h k) l
    have hh:=HierarchyExteriorGradient.canonical_gradient_bound (memLp_one_iff_integrable.mp hp.1)
      hp.2.2.1 hp.2.2.2.1 (half_pos (hr k)) ((hGap k hk h z hz).2 l)
    have he:V h k l=(Scales.Gamma q L k*ε l) • canonicalVelocity (μ h k l t):=
      CanonicalHierarchyComponent.canonical_mul _ _
    rw [he,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε l,mul_one]
    exact (mul_le_mul_of_nonneg_left hh.2.2.2 (Scales.Gamma_pos q L k).le).trans_eq (by
      field_simp [(hr k).ne'];ring)
  have hUEq (h:Fin 2):U h=(fun x=>∑k∈K,∑l:Fin 4,V h k l x):=by
    funext x
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l _
    exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L k*ε l) (μ h k l t)) x).symm
  have hUD (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (U h) (c h j+d • z):=by
    rw [hUEq h]
    apply DifferentiableAt.fun_sum
    intro k hk
    apply DifferentiableAt.fun_sum
    intro l _
    fin_cases h
    · exact (hJet k hk l z hz).1
    · exact (hJet k hk l z hz).2.1
  have hUderiv (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      fderiv ℝ (U h) (c h j+d • z)=∑k∈K,∑l:Fin 4,fderiv ℝ (V h k l) (c h j+d • z):=by
    have hv (k:Fin n) (hk:k∈K) (l:Fin 4):DifferentiableAt ℝ (V h k l) (c h j+d • z):=by
      fin_cases h
      · exact (hJet k hk l z hz).1
      · exact (hJet k hk l z hz).2.1
    rw [hUEq h,fderiv_fun_sum (fun k hk=>DifferentiableAt.fun_sum (fun l _=>hv k hk l))]
    exact Finset.sum_congr rfl (fun k hk=>fderiv_fun_sum (fun l _=>hv k hk l))
  have hMass:(∑k∈K,Scales.Gamma q L k/(r k)^2)≤2*Scales.h L^Scales.beta q:=by
    calc
      _≤∑k∈K,Scales.Gamma q L k/(Scales.R L k)^2:=by
        apply Finset.sum_le_sum
        intro k _
        exact div_le_div_of_nonneg_left (Scales.Gamma_pos q L k).le
          (pow_pos (Scales.R_pos L k) 2)
          (pow_le_pow_left₀ (Scales.R_pos L k).le (le_max_right _ _) 2)
      _≤∑k:Fin n,Scales.Gamma q L k/(Scales.R L k)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
          (fun k _ _=>div_nonneg (Scales.Gamma_pos q L k).le (sq_nonneg _))
      _≤2*Scales.h L^Scales.beta q:=gaussian_mass hq hL hScale n
  have hUAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (U h) (c h j+d • z)‖≤32*Scales.h L^Scales.beta q:=by
    rw [hUderiv h z hz]
    calc
      _≤∑k∈K,∑l:Fin 4,‖fderiv ℝ (V h k l) (c h j+d • z)‖:=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>norm_sum_le _ _))
      _≤∑k∈K,∑l:Fin 4,4*Scales.Gamma q L k/(r k)^2:=
        Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (fun l _=>hAbsolute h k hk l z hz))
      _=16*(∑k∈K,Scales.Gamma q L k/(r k)^2):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by ring)
      _≤16*(2*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMass (by norm_num)
      _=32*Scales.h L^Scales.beta q:=by ring
  have hScalar (k:Fin n) (l:Fin 4):
      Scales.Gamma q L k*((16/(r k/2)^3)*(r k*(Cc k+Cc j)+Scales.d q L k*Dy k l)+
        (4224*(Scales.a q L k)^2/(r k/2)^4)*D k l)=
      (Scales.Gamma q L k/(r k)^2)*
        (128*(Cc k+Cc j)+128*(Scales.d q L k/r k)*Dy k l+
          67584*(Scales.a q L k/r k)^2*D k l):=by
    field_simp [(hr k).ne']
    ring
  have hUDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      τ*‖fderiv ℝ (U 0) (c 0 j+d • z)-fderiv ℝ (U 1) (c 1 j+d • z)‖≤B:=by
    rw [hUderiv 0 z hz,hUderiv 1 z hz,←Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hτ.le
    change ‖_‖≤∑k∈K,_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk=>?_)
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑l:Fin 4,‖fderiv ℝ (V 0 k l) (c 0 j+d • z)-fderiv ℝ (V 1 k l) (c 1 j+d • z)‖:=norm_sum_le _ _
      _≤∑l:Fin 4,(Scales.Gamma q L k/(r k)^2)*
          (128*(Cc k+Cc j)+128*(Scales.d q L k/r k)*Dy k l+67584*(Scales.a q L k/r k)^2*D k l):=
        Finset.sum_le_sum (fun l _=>(hJet k hk l z hz).2.2.trans_eq (hScalar k l))
      _=(Scales.Gamma q L k/(r k)^2)*
          (512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
           67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)):=by
        rw [←Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
        ring
  have hFJet (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h j+d • z)) z:=by
    have hAffine:HasFDerivAt (fun z:Plane=>c h j+d • z)
        (d • ContinuousLinearMap.id ℝ Plane) z:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
    have hh:=(((hUD h z hz).hasFDerivAt.comp z hAffine).sub_const (U h (c h j))).const_smul (τ/d)
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
  have hF0 (h:Fin 2):F h 0=0:=by simp only [F,smul_zero,add_zero,sub_self]
  have hFAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤32*τ*Scales.h L^Scales.beta q:=by
    refine ⟨(hFJet h z hz).differentiableAt,?_⟩
    rw [(hFJet h z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left (hUAbs h z hz) hτ.le).trans_eq (by ring)
  have hFDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F 0-F 1) z ∧ ‖fderiv ℝ (F 0-F 1) z‖≤B:=by
    have hh:=(hFJet 0 z hz).sub (hFJet 1 z hz)
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.fderiv,←smul_sub,norm_smul,Real.norm_of_nonneg hτ.le]
    exact hUDiff z hz
  have hMean (h:Fin 2):m h=d⁻¹ • c h j:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,Complex.real_smul,Complex.ofReal_inv]
    ring
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  refine ⟨hMom,hMean,hTime,hF0,hFAbs,hFDiff,?_⟩
  intro hn0
  subst n
  constructor
  · simp only [Finset.sum_empty,mul_zero,Finset.univ_eq_empty,Finset.filter_empty]
  · intro h
    funext z
    simp only [Finset.univ_eq_empty,Finset.filter_empty,Finset.sum_empty,sub_self,smul_zero,Pi.zero_apply]

/-- OUTPUT only: SAME raw group, paid by the observer-n coordinate maximum. -/
def CoordinateCommonReceiverData (q L T κ Λ τStar Cy:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  RawCommonReceiverData q L T κ Λ τStar ε μ n G ∧
  ∀j:ℕ,j≤n→∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
    let r:=fun k:Fin n=>max (Scales.R L j) (Scales.R L k)
    let b:=fun h k l=>center (μ h k l t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let Cc:=fun k:ℕ=>‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖
    let Dy:=fun k l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 k l‖
    let D:=fun (k:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L k)) 1
      (coefficients (weight (κ/4) 1)
        (G k l 0 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)-
         G k l 1 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)))
    let B:=τ*(∑k∈K,(Scales.Gamma q L k/(r k)^2)*
      (512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
       67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)))
    let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
    let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
    let Fobs:=fun h=>(τn/τ) • F h
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    B≤135168*(τ*Scales.h L^Scales.beta q)*(6+4*Cy)*E ∧
    (∀h z,Fobs h z=(τn/d) • (U h (c h j+d • z)-U h (c h j))) ∧
    (∀h,Fobs h 0=0) ∧
    (∀h z,z∈Metric.closedBall (0:Plane) 2→
      DifferentiableAt ℝ (Fobs h) z ∧ ‖fderiv ℝ (Fobs h) z‖≤32*τn*Scales.h L^Scales.beta q) ∧
    (∀z∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (Fobs 0-Fobs 1) z ∧
      ‖fderiv ℝ (Fobs 0-Fobs 1) z‖≤135168*(τn*Scales.h L^Scales.beta q)*(6+4*Cy)*E)

private theorem coordinate_payment
    {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy) (hη:∀k:Fin n,Scales.eta q L k≤1)
    (ε:Fin 4→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hRaw:RawCommonReceiverData q L T κ Λ τStar ε μ n G):
    CoordinateCommonReceiverData q L T κ Λ τStar Cy ε μ n Φ G:=by
  classical
  refine ⟨hRaw,?_⟩
  intro j hj t ht hClock
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let K:Finset (Fin n):=Finset.univ.filter (fun k=>(k:ℕ)≠j)
  let r:=fun k:Fin n=>max (Scales.R L j) (Scales.R L k)
  let b:=fun h k l=>center (μ h k l t)
  let c:=fun h k=>HierarchyAlignedPositions.center b h k
  let Cc:=fun k:ℕ=>‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖
  let Dy:=fun k l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 k l‖
  let D:=fun (k:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L k)) 1
    (coefficients (weight (κ/4) 1)
      (G k l 0 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)-
       G k l 1 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)))
  let B:=τ*(∑k∈K,(Scales.Gamma q L k/(r k)^2)*
    (512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
     67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)))
  let U:=fun h x=>∑k∈K,HierarchyVelocitySplitting.configuration q L ε (fun k l=>μ h k l t) k x
  let F:=fun h z=>(τ/d) • (U h (c h j+d • z)-U h (c h j))
  let Fobs:=fun h=>(τn/τ) • F h
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hτ:0<τ:=Scales.tau_pos q L j
  have hd:0<d:=Scales.d_pos q L j
  have hr (k:Fin n):0<r k:=(Scales.R_pos L k).trans_le (le_max_right _ _)
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hR:=hRaw j hj t ht hClock
  have hCoords:=(hActual t ht hClock).1
  have hE:0≤E:=hCoords.2.2.2.2.2.2.2.2.1
  have hCj:Cc j≤E:=by
    rcases lt_or_eq_of_le hj with hjlt|rfl
    · exact HierarchyAlignedCenterRebase.center_le_coordinateMaximum μ Φ G t ⟨j,hjlt⟩
    · simpa only [Cc,HierarchyAlignedPositions.aligned_self,norm_zero] using hE
  have hCk (k:Fin n):Cc k+Cc j≤2*E:=
    (add_le_add (HierarchyAlignedCenterRebase.center_le_coordinateMaximum μ Φ G t k) hCj).trans_eq (by ring)
  have hDy (k:Fin n):(∑l:Fin 4,Dy k l)≤4*Cy*E:=
    (hCoords.2.2.2.1 k).trans
      (mul_le_mul_of_nonneg_left (hCoords.2.2.2.2.2.1 k).2 (mul_nonneg (by norm_num) hCy))
  have hD (k:Fin n) (l:Fin 4):0≤D k l ∧ D k l≤E:=hCoords.2.2.2.2.1 k l
  have hDSum (k:Fin n):(∑l:Fin 4,D k l)≤4*E:=by
    calc
      _≤∑_l:Fin 4,E:=Finset.sum_le_sum (fun l _=>(hD k l).2)
      _=4*E:=by simp
  have hRatios (k:Fin n):Scales.d q L k/r k≤1 ∧ (Scales.a q L k/r k)^2≤1:=by
    have hh:Scales.h L≤1:=(Scales.exp_neg_L_le_one_eighth hL).trans (by norm_num)
    have hdk:Scales.d q L k≤Scales.R L k:=
      (NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL0 k).trans
        ((mul_le_mul_of_nonneg_right hh (Scales.R_pos L k).le).trans_eq (one_mul _))
    have ha:Scales.a q L k≤Scales.d q L k:=
      (mul_le_mul_of_nonneg_left (hη k) (Scales.d_pos q L k).le).trans_eq (mul_one _)
    have haR:Scales.a q L k/r k≤1:=(div_le_one (hr k)).mpr (ha.trans (hdk.trans (le_max_right _ _)))
    exact ⟨(div_le_one (hr k)).mpr (hdk.trans (le_max_right _ _)),
      by simpa using pow_le_pow_left₀ (div_nonneg (Scales.a_pos q L k).le (hr k).le) haR 2⟩
  have hMass:(∑k∈K,Scales.Gamma q L k/(r k)^2)≤2*Scales.h L^Scales.beta q:=by
    calc
      _≤∑k∈K,Scales.Gamma q L k/(Scales.R L k)^2:=by
        apply Finset.sum_le_sum
        intro k _
        exact div_le_div_of_nonneg_left (Scales.Gamma_pos q L k).le
          (pow_pos (Scales.R_pos L k) 2)
          (pow_le_pow_left₀ (Scales.R_pos L k).le (le_max_right _ _) 2)
      _≤∑k:Fin n,Scales.Gamma q L k/(Scales.R L k)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
          (fun k _ _=>div_nonneg (Scales.Gamma_pos q L k).le (sq_nonneg _))
      _≤2*Scales.h L^Scales.beta q:=gaussian_mass hq hL hScale n
  have hPay:0≤67584*(6+4*Cy)*E:=by positivity
  have hRow (k:Fin n):
      512*(Cc k+Cc j)+128*(Scales.d q L k/r k)*(∑l:Fin 4,Dy k l)+
        67584*(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)≤67584*(6+4*Cy)*E:=by
    have hb:Scales.d q L k/r k*(∑l:Fin 4,Dy k l)≤4*Cy*E:=
      ((mul_le_mul_of_nonneg_right (hRatios k).1 (Finset.sum_nonneg (fun l _=>norm_nonneg _))).trans_eq (one_mul _)).trans (hDy k)
    have hc:(Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)≤4*E:=
      ((mul_le_mul_of_nonneg_right (hRatios k).2 (Finset.sum_nonneg (fun l _=>(hD k l).1))).trans_eq (one_mul _)).trans (hDSum k)
    calc
      _=512*(Cc k+Cc j)+128*((Scales.d q L k/r k)*(∑l:Fin 4,Dy k l))+
        67584*((Scales.a q L k/r k)^2*(∑l:Fin 4,D k l)):=by ring
      _≤512*(2*E)+128*(4*Cy*E)+67584*(4*E):=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hCk k) (by norm_num))
          (mul_le_mul_of_nonneg_left hb (by norm_num))) (mul_le_mul_of_nonneg_left hc (by norm_num))
      _≤67584*(6+4*Cy)*E:=by nlinarith only [hE,mul_nonneg hCy hE]
  have hB:B≤135168*(τ*Scales.h L^Scales.beta q)*(6+4*Cy)*E:=by
    change τ*(∑k∈K,_ )≤_
    calc
      _≤τ*(∑k∈K,(Scales.Gamma q L k/(r k)^2)*(67584*(6+4*Cy)*E)):=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>
          mul_le_mul_of_nonneg_left (hRow k) (div_nonneg (Scales.Gamma_pos q L k).le (sq_nonneg _)))) hτ.le
      _=τ*((∑k∈K,Scales.Gamma q L k/(r k)^2)*(67584*(6+4*Cy)*E)):=by rw [Finset.sum_mul]
      _≤τ*((2*Scales.h L^Scales.beta q)*(67584*(6+4*Cy)*E)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass hPay) hτ.le
      _=135168*(τ*Scales.h L^Scales.beta q)*(6+4*Cy)*E:=by ring
  have hrτ:0≤τn/τ:=div_nonneg (Scales.tau_pos q L n).le hτ.le
  have hExact (h:Fin 2) (z:Plane):Fobs h z=(τn/d) • (U h (c h j+d • z)-U h (c h j)):=by
    simp only [Fobs,Pi.smul_apply,F,smul_smul]
    congr 1
    field_simp [hτ.ne',hd.ne']
  have hZero (h:Fin 2):Fobs h 0=0:=by
    simp only [Fobs,Pi.smul_apply,F,smul_zero,add_zero,sub_self]
  have hAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs h) z ∧ ‖fderiv ℝ (Fobs h) z‖≤32*τn*Scales.h L^Scales.beta q:=by
    have hh:=(hR.2.2.2.2.1 h z hz).1.hasFDerivAt.const_smul (τn/τ)
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.fderiv,norm_smul,Real.norm_of_nonneg hrτ]
    exact (mul_le_mul_of_nonneg_left (hR.2.2.2.2.1 h z hz).2 hrτ).trans_eq (by field_simp [hτ.ne'];ring)
  have hDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (Fobs 0-Fobs 1) z ∧
      ‖fderiv ℝ (Fobs 0-Fobs 1) z‖≤135168*(τn*Scales.h L^Scales.beta q)*(6+4*Cy)*E:=by
    have he:Fobs 0-Fobs 1=(τn/τ) • (F 0-F 1):=by
      ext z
      simp only [Fobs,Pi.sub_apply,Pi.smul_apply,smul_sub]
    rw [he]
    have hh:=(hR.2.2.2.2.2.1 z hz).1.hasFDerivAt.const_smul (τn/τ)
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.fderiv,norm_smul,Real.norm_of_nonneg hrτ]
    exact (mul_le_mul_of_nonneg_left ((hR.2.2.2.2.2.1 z hz).2.trans hB) hrτ).trans_eq
      (by field_simp [hτ.ne'])
  exact ⟨hB,hExact,hZero,hAbs,hDiff⟩

private theorem given_phase_parameter_jet {q L δ T Cphase Cres:ℝ} (_hT:0<T) (hT1:T≤1)
    {j N:ℕ} (hj:j≤N)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn 1 Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn 1 (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ0 j i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)))
    (Φ:ℝ→ℝ)
    (hΦ:PhaseWitnessData q L δ 0 (T/Scales.tau q L j) Cphase Cres j N Ω μ Φ)
    (hBox:∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let y:=fun z i=>centers ν i z
    let γ:=fun z=>CenteredChart.axesCLM (y z)
    ∀t∈Ioo (0:ℝ) T,
      let u:=t/τ
      HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N Ω μ ∧
      let v:=fun i=>centroidRate (ν i) un u
      let gdot:=CenteredChart.axesCLM v
      let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
      let e:=fun i=>deriv (centroid (ν i)) u-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
      let Hl:=HierarchyNormalizedRemoteSplit.centered 0 τ d
        (HierarchyNormalizedRemoteSplit.lower q L j strength μ) u m
      let Hu:=HierarchyNormalizedRemoteSplit.centered 0 τ d
        (HierarchyNormalizedRemoteSplit.upper q L N j strength μ) u m
      let xdot:=SourceOffsetProjection.projected (fun i=>y u i-m) Hl+
        SourceOffsetProjection.projected (fun i=>y u i-m) Hu+SourceOffsetProjection.Loff e
      let vNative:FullChartSmooth.Parameters:=
        ((fderiv ℝ SourceShapeProjection.shapeMap (γ u)) gdot,
          ((((deriv (fun z=>(γ z).1.1) u/(γ u).1.1).im+
            (deriv (fun z=>(γ z).1.2) u/(γ u).1.2).im)/2),xdot))
      ∀tinObs τObs sObs:ℝ,time tinObs τObs sObs=t→
        HasDerivAt (fun z=>actualParameters q L μ j Φ (time tinObs τObs z))
          ((τObs/τ) • vNative) sObs ∧
        deriv (fun z=>actualParameters q L μ j Φ (time tinObs τObs z)) sObs=
          (τObs/τ) • vNative:=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centers ν i z
  let γ:=fun z=>CenteredChart.axesCLM (y z)
  let Θ:=fun z=>Φ (time 0 τ z)
  let pNative:=fun z=>(SourceShapeProjection.shapeMap (γ z),(Θ z,SourceOffsetProjection.Loff (y z)))
  have hτ:0<τ:=Scales.tau_pos q L j
  intro t ht
  let u:=t/τ
  have hTime:time 0 τ u=t:=by
    dsimp only [time,u]
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have ht1:time 0 τ u∈Ioo (0:ℝ) 1:=by
    rw [hTime]
    exact ⟨ht.1,ht.2.trans_le hT1⟩
  have hRaw:=HierarchySourceOffsetEquationC1.equation_at zero_lt_one hj hflow hΩtr hΩ1 hΩTop
    μ μ0 htr hInit h1 hTop hc hμ ht1
  refine ⟨hRaw,?_⟩
  have hPath (z:ℝ):actualParameters q L μ j Φ (time 0 τ z)=pNative z:=rfl
  let v:=fun i=>centroidRate (ν i) un u
  let gdot:=CenteredChart.axesCLM v
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hl:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L j strength μ) u m
  let Hu:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L N j strength μ) u m
  let xdot:=SourceOffsetProjection.projected (fun i=>y u i-m) Hl+
    SourceOffsetProjection.projected (fun i=>y u i-m) Hu+SourceOffsetProjection.Loff e
  let vShape:=(fderiv ℝ SourceShapeProjection.shapeMap (γ u)) gdot
  let vPhase:=(((deriv (fun z=>(γ z).1.1) u/(γ u).1.1).im+
    (deriv (fun z=>(γ z).1.2) u/(γ u).1.2).im)/2)
  let vNative:FullChartSmooth.Parameters:=(vShape,(vPhase,xdot))
  have hD (i:Fin 4):HasDerivAt (fun z=>y z i) (v i) u:=(hRaw.1.2 i).2.2.2.2.2.2.1
  have hy:HasDerivAt y v u:=hasDerivAt_pi.mpr hD
  have hγ:HasDerivAt γ gdot u:=CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt u hy
  have hBoxAt:γ u∈SourceQuietChartClosure.sourceBox:=by
    have hh:=hBox t (Ioo_subset_Icc_self ht)
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ j i t)))∈_ at hh
    change CenteredChart.axesCLM (fun i=>center (density d 1 (μ j i (time 0 τ u))))∈_
    rw [hTime]
    exact hh
  obtain ⟨pgeo,hpgeo,hξgeo,hGeo⟩:=hBoxAt
  have hDom:FullChartSmooth.inverseTuple pgeo∈ForwardChart.domain pgeo.2.1:=
    ForwardChart.inverseTuple_mem_domain pgeo.2.1 pgeo
      ⟨smallSaddleBox_subset_inverseSaddleDomain hpgeo,mem_univ _⟩
      (by simp only [sub_self,abs_zero];positivity)
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) SourceShapeProjection.shapeMap (γ u):=by
    rw [hGeo]
    exact (ForwardChart.contDiffAt_forward pgeo.2.1 _ hDom).fst
  have hShape:HasDerivAt (fun z=>SourceShapeProjection.shapeMap (γ z)) vShape u:=
    ((hSmooth.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt u hγ
  have hu:u∈Ioo (-(0/Scales.tau q L j)) (T/Scales.tau q L j):=by
    simp only [zero_div,neg_zero,mem_Ioo]
    change 0<u ∧ u<T/τ
    exact ⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hPhase:HasDerivAt Θ vPhase u:=hΦ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
  have hXi:HasDerivAt (fun z=>SourceOffsetProjection.Loff (y z)) xdot u:=hRaw.2.2.1
  intro tinObs τObs sObs he
  let clock:=fun z=>time tinObs τObs z/τ
  have hClockAt:clock sObs=u:=by dsimp only [clock,u];rw [he]
  have hClock:HasDerivAt clock (τObs/τ) sObs:=by
    simpa only [clock,time,id_eq,mul_one] using
      ((((hasDerivAt_id sObs).const_mul τObs).const_add tinObs).div_const τ)
  have hPathObs:(fun z=>actualParameters q L μ j Φ (time tinObs τObs z))=
      (fun z=>pNative (clock z)):=by
    funext z
    have hc:time 0 τ (clock z)=time tinObs τObs z:=by
      dsimp only [time,clock]
      rw [zero_add,mul_div_cancel₀ _ hτ.ne']
    rw [←hc,hPath]
  have hShapeObs:HasDerivAt (fun z=>SourceShapeProjection.shapeMap (γ (clock z)))
      ((τObs/τ) • vShape) sObs:=by
    have hAt:HasDerivAt (fun z=>SourceShapeProjection.shapeMap (γ z)) vShape (clock sObs):=by
      rw [hClockAt];exact hShape
    exact hAt.scomp sObs hClock
  have hPhaseObs:HasDerivAt (fun z=>Θ (clock z)) ((τObs/τ) • vPhase) sObs:=by
    have hAt:HasDerivAt Θ vPhase (clock sObs):=by rw [hClockAt];exact hPhase
    exact hAt.scomp sObs hClock
  have hXiObs:HasDerivAt (fun z=>SourceOffsetProjection.Loff (y (clock z)))
      ((τObs/τ) • xdot) sObs:=by
    have hAt:HasDerivAt (fun z=>SourceOffsetProjection.Loff (y z)) xdot (clock sObs):=by
      rw [hClockAt];exact hXi
    exact hAt.scomp sObs hClock
  have hFull:HasDerivAt (fun z=>pNative (clock z)) ((τObs/τ) • vNative) sObs:=
    hShapeObs.prodMk (hPhaseObs.prodMk hXiObs)
  have hActual:HasDerivAt (fun z=>actualParameters q L μ j Φ (time tinObs τObs z))
      ((τObs/τ) • vNative) sObs:=hPathObs.symm ▸ hFull
  exact ⟨hActual,hActual.deriv⟩

/-- Literal native rate; transparent and used only inside the output packet. -/
private def nativeParameterRate (q L:ℝ) (N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (t:ℝ):FullChartSmooth.Parameters:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centers ν i z
  let γ:=fun z=>CenteredChart.axesCLM (y z)
  let v:=fun i=>centroidRate (ν i) un u
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hl:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L j strength μ) u m
  let Hu:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L N j strength μ) u m
  ((fderiv ℝ SourceShapeProjection.shapeMap (γ u)) (CenteredChart.axesCLM v),
    ((((deriv (fun z=>(γ z).1.1) u/(γ u).1.1).im+
      (deriv (fun z=>(γ z).1.2) u/(γ u).1.2).im)/2),
      SourceOffsetProjection.projected (fun i=>y u i-m) Hl+
        SourceOffsetProjection.projected (fun i=>y u i-m) Hu+SourceOffsetProjection.Loff e))

/-- OUTPUT only: BOTH actual packets, observed-clock vector jets and a raw right norm slope. -/
def ActualParameterJetsData (q L T:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  ∀j:Fin (n+1),∀t∈Ioo (0:ℝ) T,
    (∀h:Fin 2,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0
      (t/Scales.tau q L j) j N (Ω h) (μ h)) ∧
    ∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
      let ratio:=Scales.tau q L n/Scales.tau q L j
      let R:=fun h=>nativeParameterRate q L N (Ω h) (μ h) j t
      let P:=fun h z=>actualParameters q L (μ h) j (Φ j h)
        (time tinObs (Scales.tau q L n) z)
      let dP:=fun z=>P 1 z-P 0 z
      (∀h:Fin 2,HasDerivAt (P h) (ratio • R h) sObs ∧ deriv (P h) sObs=ratio • R h) ∧
      HasDerivAt dP (ratio • (R 1-R 0)) sObs ∧ deriv dP sObs=ratio • (R 1-R 0) ∧
      ∀ε:ℝ,0<ε→∀ᶠh in 𝓝[>] (0:ℝ),
        (‖dP (sObs+h)‖-‖dP sObs‖)/h<‖ratio • (R 1-R 0)‖+ε

private theorem given_pair_parameter_jets {q L δ T Cphase Cres:ℝ}
    (hT:0<T) (hT1:T≤1) {n N:ℕ} (hn:n≤N)
    {Ω:Fin 2→ℝ→Plane→ℝ} {Ω0:Fin 2→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h))
    (hΩ1:∀h,MemLp (Ω0 h) 1 volume) (hΩTop:∀h,MemLp (Ω0 h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h,∀k≤N,∀i,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h))
    (hInit:∀h,Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h))
    (h1:∀h,∀k≤N,∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h,∀k≤N,∀i,MemLp (μ0 h k i) ⊤ volume)
    (hc:∀h,∀j≤n,∀i,HasCompactSupport (μ0 h j i))
    (hμ:∀h,∀j≤n,∀i,AEStronglyMeasurable (Function.uncurry (μ h j i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)))
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hΦ:∀j:Fin (n+1),∀h,PhaseWitnessData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres j N (Ω h) (μ h) (Φ j h))
    (hBox:∀h,∀j≤n,∀t∈Icc (0:ℝ) T,CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈SourceQuietChartClosure.sourceBox):
    ActualParameterJetsData q L T n N Ω μ Φ:=by
  intro j t ht
  have hj:(j:ℕ)≤n:=Nat.le_of_lt_succ j.isLt
  have hGiven (h:Fin 2):=given_phase_parameter_jet hT hT1 (hj.trans hn)
    (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ0 h) (htr h) (hInit h)
    (h1 h) (hTop h) (hc h j hj) (hμ h j hj) (Φ j h) (hΦ j h) (hBox h j hj)
  refine ⟨fun h=>(hGiven h t ht).1,?_⟩
  intro tinObs sObs he
  let ratio:=Scales.tau q L n/Scales.tau q L j
  let R:=fun h=>nativeParameterRate q L N (Ω h) (μ h) j t
  let P:=fun h z=>actualParameters q L (μ h) j (Φ j h)
    (time tinObs (Scales.tau q L n) z)
  let dP:=fun z=>P 1 z-P 0 z
  have hJet (h:Fin 2):HasDerivAt (P h) (ratio • R h) sObs ∧
      deriv (P h) sObs=ratio • R h:=(hGiven h t ht).2 tinObs (Scales.tau q L n) sObs he
  have hPair:HasDerivAt dP (ratio • (R 1-R 0)) sObs:=by
    apply ((hJet 1).1.sub (hJet 0).1).congr_deriv
    exact (smul_sub ratio (R 1) (R 0)).symm
  refine ⟨hJet,hPair,hPair.deriv,?_⟩
  intro ε hε
  have hShift:HasDerivAt (fun h=>dP (sObs+h)) (ratio • (R 1-R 0)) 0:=by
    have hAt:HasDerivAt dP (ratio • (R 1-R 0)) (sObs+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hPair
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le
    (s:=Ioi (0:ℝ)) (lt_add_of_pos_right ‖ratio • (R 1-R 0)‖ hε)
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  change (‖dP (sObs+h)‖-‖dP sObs‖)/h<‖ratio • (R 1-R 0)‖+ε
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using hh

def SelectedCommonLowerJetsCapability (Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ

private theorem strengthen {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hCy:1≤Cy)
    {ε ηQuiet:ℝ} (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedPrefixLowerFieldCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCommonLowerJetsCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedCommonLowerJetsCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hTransport (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ h k i=0:=by
    fin_cases h
    · exact ⟨hQP.1,hQP.2.2.2.2.2.1,fun k hk i=>⟨(hQP.2.2.2.2.2.2.1 k hk i).1,
        (hQP.2.2.2.2.2.2.1 k hk i).2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hQP.2.2.2.2.2.2.2 k hk i).2⟩
    · exact ⟨hTP.1,hTP.2.2.2.2.2.1,fun k hk i=>⟨(hTP.2.2.2.2.2.2.1 k hk i).1,
        (hTP.2.2.2.2.2.2.1 k hk i).2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hTP.2.2.2.2.2.2.2 k hk i).2⟩
  have hΩtr (h:Fin 2):Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h):=by
    fin_cases h
    · exact hQP.2.1
    · exact hTP.2.1
  have hΩ1 (h:Fin 2):MemLp (Ω0 h) 1 volume:=by
    fin_cases h
    · exact hQP.2.2.1
    · exact hTP.2.2.1
  have hΩTop (h:Fin 2):MemLp (Ω0 h) ⊤ volume:=by
    fin_cases h
    · exact hQP.2.2.2.1
    · exact hTP.2.2.2.1
  have hInit (h:Fin 2):Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h):=by
    fin_cases h
    · exact Eventually.of_forall (fun x=>congrFun hQP.2.2.2.2.1 x)
    · exact Eventually.of_forall (fun x=>congrFun hTP.2.2.2.2.1 x)
  have hCS (h:Fin 2) (j:ℕ) (hj:j≤n) (i:Fin 4):HasCompactSupport (μ0 h j i):=by
    fin_cases h
    · exact (hQP.2.2.2.2.2.2.1 j (hj.trans hn.le) i).2.2.2.2.1
    · exact (hTP.2.2.2.2.2.2.1 j (hj.trans hn.le) i).2.2.2.2.1
  have hASM (h:Fin 2) (j:ℕ) (hj:j≤n) (i:Fin 4):
      AEStronglyMeasurable (Function.uncurry (μ h j i))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=by
    fin_cases h
    · exact (hQP.2.2.2.2.2.2.1 j (hj.trans hn.le) i).2.2.2.2.2
    · exact (hTP.2.2.2.2.2.2.1 j (hj.trans hn.le) i).2.2.2.2.2
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ h j i t x=0:=by
    fin_cases h
    · let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
      have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hQP.1 hQP.2.1 hQP.2.2.1 hQP.2.2.2.1
        (QuietHierarchyInitialCarrier.tag eQ p j) (QuietHierarchyInitialCarrier.initialTag q L B p j)
        (hQP.2.2.2.2.2.1 j)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hQData t (hTime t ht) k).2.2.1.le) i
    · have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hTP.1 hTP.2.1 hTP.2.2.1 hTP.2.2.2.1
        (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j)
        (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j) (hTP.2.2.2.2.2.1 j)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hMacro t ht j hj)) i
  have hMargin:Scales.h L/2≤δ:=by
    have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 0
    have ha:0≤Scales.a q L 0:=(Scales.a_pos q L 0).le
    simp only [Scales.R,Scales.d,Nat.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,Real.exp_zero,Real.one_rpow,mul_one] at hm ha
    nlinarith only [hm,ha,hδ]
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  have hBoxAll (h:Fin 2) (j:ℕ) (hj:j≤n) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))∈
        SourceQuietChartClosure.sourceBox:=by
    let k:Fin ((n:ℕ)+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have hp:=(hΦ.2.2.1 t ht h k).2
    exact ⟨actualParameters q L (μ h) j (Φ k h) t,hp.1,hp.2.1,hp.2.2⟩
  have hJets:ActualParameterJetsData q L T n N Ω μ Φ:=
    given_pair_parameter_jets hT hEnd hn.le (fun h=>(hTransport h).1) hΩtr hΩ1 hΩTop
      μ μ0 (fun h k _ i=>(hTransport h).2.1 k i) hInit
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.1)
      hCS hASM Φ (fun j h=>(hΦ.1 j).1 h) hBoxAll
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hRaw:RawCommonReceiverData q L T (1/4) Λ τStar strength μ n G:=
    raw_from_donors (fun _=>hEnd) hq hNumeric.1 hNumeric.2.1 hδ.le hδmax hMargin
      (fun _=>hn.le) (fun k=>(hNumeric.2.2.1 k).2.2.le)
      strength (fun i=>by fin_cases i <;> norm_num [strength])
      (fun h=>(hTransport h).1) μ μ0 (fun h k _ i=>(hTransport h).2.1 k i)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.2)
      hCarrier G hG.1.1.1.1
  have hField:CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G:=
    coordinate_payment hq hNumeric.1 hNumeric.2.1 (zero_le_one.trans hCy)
      (fun k=>(hNumeric.2.2.1 k).2.2.le) strength μ Φ G hG.2.1 hRaw
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,
    hG.2.2.2.2.2.2,hField,hJets⟩

private theorem forget {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedCommonLowerJetsCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedPrefixLowerFieldCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedPrefixLowerFieldCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1⟩)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  apply (HierarchyQuietSelectedPrefixLowerFieldC1.exists_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hTop:=hFam.1
  have hLower:=hFam.2.1
  have hInitial:=hFam.2.2.1
  have hAdjacent:=hFam.2.2.2.1
  have hAlignment:=hFam.2.2.2.2.1
  have hComparison:=hFam.2.2.2.2.2.1
  have hPhase:=hFam.2.2.2.2.2.2.1
  have hResidual:=hFam.2.2.2.2.2.2.2.1
  have hRelative:=hFam.2.2.2.2.2.2.2.2.1
  have hGrowth:=hFam.2.2.2.2.2.2.2.2.2.1
  have hScaled:=hFam.2.2.2.2.2.2.2.2.2.2.1
  have hNeutral:=hFam.2.2.2.2.2.2.2.2.2.2.2.1
  have hUpper:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBudget:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaths:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrent:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordinate:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLowerShape:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphSlope:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrentPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQuietStable:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphMaximum:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPrefix:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen hq hδ hδmax h3.1 degrees hNumeric hQuiet hTop.2.1 hPrefix
  exact ⟨hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,hRelative,hGrowth,
    hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope,
    hCurrentPatch,hQuietStable,hGraphMaximum,forget hNew,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedCommonLowerJetsC1
