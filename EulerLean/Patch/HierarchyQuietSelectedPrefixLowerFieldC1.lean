import EulerLean.Patch.HierarchyQuietSelectedLowerGraphMaximumC1

/-! Raw all-prefix centered lower fields on the SAME actual graphs.
No projection constant or independently selected graph is introduced. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedPrefixLowerFieldC1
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

/-- OUTPUT only: genuine moments and raw centered-field derivatives. -/
def RawCenteredLowerFieldData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun h k l=>center (μ h k l t)
    let c:=fun h k=>HierarchyAlignedPositions.center b h k
    let m:=fun h=>Vortex.centroid
      (center (density d 1 (μ h n 0 t))) (center (density d 1 (μ h n 1 t)))
      (center (density d 1 (μ h n 2 t))) (center (density d 1 (μ h n 3 t)))
    let Cc:=fun k=>‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖
    let Dy:=fun k l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 k l‖
    let D:=fun (k:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L k)) 1
      (coefficients (weight (κ/4) 1)
        (G k l 0 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)-
         G k l 1 ((t/Scales.tau q L k)/(Scales.eta q L k)^2)))
    let B:=τ*(∑k:Fin n,(Scales.Gamma q L k/(Scales.R L k)^2)*
      (512*Cc k+128*Scales.positionRatio q L k*(∑l:Fin 4,Dy k l)+
       67584*(Scales.a q L k/Scales.R L k)^2*(∑l:Fin 4,D k l)))
    let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
    let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i) ∧
    (∀h,m h=d⁻¹ • c h n) ∧
    time 0 τ (t/τ)=t ∧
    (∀h,F h=HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.lower q L n ε (μ h)) (t/τ) (m h)) ∧
    (∀h,F h 0=0) ∧
    (∀h z,z∈Metric.closedBall (0:Plane) 2→
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤32*τ*Scales.h L^Scales.beta q) ∧
    (∀z∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (F 0-F 1) z ∧
      ‖fderiv ℝ (F 0-F 1) z‖≤B) ∧
    (n=0→B=0 ∧ ∀h,F h=0)

/-- OUTPUT only: every smaller observer uses the literal restriction of G. -/
def AllPrefixLowerFieldData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:ℕ,∀hj:j≤n,RawCenteredLowerFieldData q L T κ Λ τStar ε μ j
    (fun k=>G (k.castLE hj))

private theorem centered_from_donors
    {q L T δ κ Λ J R M C τStar:ℝ} {hκ:0<κ}
    {H:Fin 2→ℝ} {N:Fin 2→ℕ} {n:ℕ}
    (_hT:0<T) (hTH:∀h,T≤H h) (hq:3≤q) (hL:Real.log 8≤L)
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
    RawCenteredLowerFieldData q L T κ Λ τStar ε μ n G:=by
  classical
  dsimp only [RawCenteredLowerFieldData]
  intro t ht hClock
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j l=>center (μ h j l t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
     67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
  let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let V:=fun h (j:Fin n) l=>canonicalVelocity (fun y=>(Scales.Gamma q L j*ε l)*μ h j l t y)
  let m:=fun h=>Vortex.centroid
    (center (density d 1 (μ h n 0 t))) (center (density d 1 (μ h n 1 t)))
    (center (density d 1 (μ h n 2 t))) (center (density d 1 (μ h n 3 t)))
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have htH:∀h,t∈Icc (0:ℝ) (H h):=fun h=>⟨ht.1,ht.2.trans (hTH h)⟩
  have hjN (h:Fin 2) (j:Fin n):(j:ℕ)≤N h:=j.isLt.le.trans (hnN h)
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ hδmax hMargin
    hflow μ μ0 htr h1 hTop hpos hmass t htH
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t)
    (fun h j hj l=>hcarrier h t ht j hj l)
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun y:Plane=>μ h n i t y • y) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h n i t) y • y) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i:=
    SourceProbabilityMoments.centroid hd (hGeometry.1 h n (hnN h) i).2.1
      (hcarrier h t ht n (hnN h) i)
  have hFar (j:Fin n):4*Scales.a q L j≤Scales.R L j/2:=by
    have hηj:Scales.eta q L j≤1:=hη j
    have ha:Scales.a q L j≤Scales.d q L j:=
      (mul_le_mul_of_nonneg_left hηj (Scales.d_pos q L j).le).trans_eq (mul_one _)
    have hdj:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
      (Scales.L_pos_of_log_eight_le hL).le j
    have hh:=mul_le_mul_of_nonneg_right (Scales.exp_neg_L_le_one_eighth hL) (Scales.R_pos L j).le
    have hh':Scales.h L*Scales.R L j≤Scales.R L j/8:=hh.trans_eq (by ring)
    calc
      _≤4*(Scales.R L j/8):=mul_le_mul_of_nonneg_left (ha.trans (hdj.trans hh')) (by norm_num)
      _=Scales.R L j/2:=by ring
  have hPosition (j:Fin n) (l:Fin 4) (z:Plane):
      ‖(c 0 n+d • z-b 0 j l)-(c 1 n+d • z-b 1 j l)‖≤
        Scales.R L j*Cc j+Scales.d q L j*Dy j l:=by
    have hj:=HierarchyAlignedPositions.position_difference q L b n j l
    rw [add_assoc] at hj
    have he:(c 0 n+d • z-b 0 j l)-(c 1 n+d • z-b 1 j l)=
        -(Scales.R L j • HierarchyAlignedPositions.alignedCenterDifference L b n j+
          Scales.d q L j • (HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
            HierarchyAlignedPositions.normalizedPosition q L b 1 j l)):=by
      rw [add_sub_right_comm (c 0 n) (d • z) (b 0 j l),
        add_sub_right_comm (c 1 n) (d • z) (b 1 j l),add_sub_add_right_eq_sub,
        sub_sub_sub_comm,hj]
      change HierarchyAlignedPositions.centerDifference b n-
        (HierarchyAlignedPositions.centerDifference b n+_)=_
      exact sub_add_eq_sub_sub _ _ _ |>.trans (by simp)
    rw [he,norm_neg]
    exact (norm_add_le _ _).trans_eq (by
      simp only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L j).le,
        Real.norm_of_nonneg (Scales.d_pos q L j).le,Cc,Dy])
  have hBallPoint (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      c h n+d • z∈Metric.closedBall (c h n) (2*d):=by
    have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    simp only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hz' hd.le).trans_eq (mul_comm _ _)
  have hRadius (j:Fin n):max (Scales.R L n) (Scales.R L j)/2=Scales.R L j/2:=by
    rw [max_eq_right (StoppedHierarchySeparation.radius_antitone
      (Scales.L_pos_of_log_eight_le hL).le j.isLt.le)]
  have hGap (j:Fin n) (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      (∀l:Fin 4,Scales.R L j/2≤‖c h n+d • z-b h j l‖) ∧
      (∀l:Fin 4,∀ᵐy∂(volume:Measure Plane),μ h j l t y≠0→
        Scales.R L j/2≤‖c h n+d • z-y‖):=by
    simpa only [hRadius j,b,CorrectedEnergyStatic.center] using hGeometry.2.2 n j (Ne.symm (Nat.ne_of_lt j.isLt))
      hnN (fun h=>hjN h j) h (c h n+d • z) (hBallPoint h z hz)
  have hJet (j:Fin n) (l:Fin 4) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (V 0 j l) (c 0 n+d • z) ∧
      DifferentiableAt ℝ (V 1 j l) (c 1 n+d • z) ∧
      ‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖≤
        Scales.Gamma q L j*((16/(Scales.R L j/2)^3)*(Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
          (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l):=by
    have hτj:=Scales.tau_pos q L j
    have hRj:=Scales.R_pos L j
    have hs:t/Scales.tau q L j∈Icc (0:ℝ) (min (T/Scales.tau q L j) τStar):=
      ⟨div_nonneg ht.1 hτj.le,le_min (div_le_div_of_nonneg_right ht.2 hτj.le) (hClock j)⟩
    have hp:=(hDonor j l).2.2.2.2 ⟨t/Scales.tau q L j,hs⟩ (Scales.R L j/2)
      (half_pos (Scales.R_pos L j)) (hFar j) (c 0 n+d • z) (c 1 n+d • z)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using (hGap j 0 z hz).1 l)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using (hGap j 1 z hz).1 l)
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,hF,hK,_,_,_,hDiff,_⟩
    refine ⟨hF,hK,?_⟩
    change ‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖≤_ at hDiff
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one] at hDiff
    exact hDiff.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hPosition j l z) (by positivity)) le_rfl)
      (Scales.Gamma_pos q L j).le)
  have hAbsolute (h:Fin 2) (j:Fin n) (l:Fin 4) (z:Plane)
      (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (V h j l) (c h n+d • z)‖≤4*Scales.Gamma q L j/(Scales.R L j)^2:=by
    have hp:=hGeometry.1 h j (hjN h j) l
    have hh:=HierarchyExteriorGradient.canonical_gradient_bound (memLp_one_iff_integrable.mp hp.1)
      hp.2.2.1 hp.2.2.2.1 (half_pos (Scales.R_pos L j)) ((hGap j h z hz).2 l)
    have he:V h j l=(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t):=
      CanonicalHierarchyComponent.canonical_mul _ _
    rw [he,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one]
    exact (mul_le_mul_of_nonneg_left hh.2.2.2 (Scales.Gamma_pos q L j).le).trans_eq (by
      field_simp [(Scales.R_pos L j).ne'];ring)
  have hUEq (h:Fin 2):U h=(fun x=>∑j:Fin n,∑l:Fin 4,V h j l x):=by
    funext x
    simp only [U,HierarchyNormalizedRemoteSplit.lower,HierarchyVelocitySplitting.configuration]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L j*ε l) (μ h j l t)) x).symm
  have hUD (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (U h) (c h n+d • z):=by
    rw [hUEq h]
    apply DifferentiableAt.fun_sum
    intro j _
    apply DifferentiableAt.fun_sum
    intro l _
    fin_cases h
    · exact (hJet j l z hz).1
    · exact (hJet j l z hz).2.1
  have hUderiv (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      fderiv ℝ (U h) (c h n+d • z)=∑j:Fin n,∑l:Fin 4,fderiv ℝ (V h j l) (c h n+d • z):=by
    have hv (j:Fin n) (l:Fin 4):DifferentiableAt ℝ (V h j l) (c h n+d • z):=by
      fin_cases h
      · exact (hJet j l z hz).1
      · exact (hJet j l z hz).2.1
    rw [hUEq h,fderiv_fun_sum (fun j _=>DifferentiableAt.fun_sum (fun l _=>hv j l))]
    apply Finset.sum_congr rfl
    intro j _
    exact fderiv_fun_sum (fun l _=>hv j l)
  have hMass:(∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2)≤2*Scales.h L^Scales.beta q:=by
    have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
    have hr:0<Scales.nu q-2:=sub_pos.mpr (Scales.two_lt_nu hq)
    have hDecay:Real.log 2≤L*(Scales.nu q-2):=by
      rw [Scales.nu_sub_two hq]
      nlinarith only [hScale]
    have hs:=Scales.ExteriorHierarchySums.radius_power_sum_le hL0 hr hDecay 0 n
    have hR0:Scales.R L 0^(Scales.nu q-2)=1:=by simp [Scales.R]
    simp only [Nat.zero_add,hR0,mul_one] at hs
    calc
      _=Scales.h L^Scales.beta q*(∑j∈Finset.range n,Scales.R L j^(Scales.nu q-2)):=by
        rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L j 2)
      _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      _=2*Scales.h L^Scales.beta q:=mul_comm _ _
  have hUAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (U h) (c h n+d • z)‖≤32*Scales.h L^Scales.beta q:=by
    rw [hUderiv h z hz]
    calc
      _≤∑j:Fin n,∑l:Fin 4,‖fderiv ℝ (V h j l) (c h n+d • z)‖:=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>norm_sum_le _ _))
      _≤∑j:Fin n,∑l:Fin 4,4*Scales.Gamma q L j/(Scales.R L j)^2:=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun l _=>hAbsolute h j l z hz))
      _=16*(∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _≤16*(2*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMass (by norm_num)
      _=32*Scales.h L^Scales.beta q:=by ring
  have hScalar (j:Fin n) (l:Fin 4):
      Scales.Gamma q L j*((16/(Scales.R L j/2)^3)*(Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
        (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l)=
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        (128*Cc j+128*Scales.positionRatio q L j*Dy j l+
          67584*(Scales.a q L j/Scales.R L j)^2*D j l):=by
    dsimp only [Scales.positionRatio]
    field_simp [(Scales.R_pos L j).ne']
    ring
  have hUDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      τ*‖fderiv ℝ (U 0) (c 0 n+d • z)-fderiv ℝ (U 1) (c 1 n+d • z)‖≤B:=by
    rw [hUderiv 0 z hz,hUderiv 1 z hz,←Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hτ.le
    change ‖_‖≤∑j:Fin n,_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_)
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑l:Fin 4,‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖:=norm_sum_le _ _
      _≤∑l:Fin 4,(Scales.Gamma q L j/(Scales.R L j)^2)*
          (128*Cc j+128*Scales.positionRatio q L j*Dy j l+67584*(Scales.a q L j/Scales.R L j)^2*D j l):=by
        apply Finset.sum_le_sum
        intro l _
        exact (hJet j l z hz).2.2.trans_eq (hScalar j l)
      _=(Scales.Gamma q L j/(Scales.R L j)^2)*
          (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
           67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)):=by
        rw [←Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
        ring
  have hFJet (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h n+d • z)) z:=by
    have hAffine:HasFDerivAt (fun z:Plane=>c h n+d • z)
        (d • ContinuousLinearMap.id ℝ Plane) z:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
    have hh:=(((hUD h z hz).hasFDerivAt.comp z hAffine).sub_const (U h (c h n))).const_smul (τ/d)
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
  have hMean (h:Fin 2):m h=d⁻¹ • c h n:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,Complex.real_smul,Complex.ofReal_inv]
    ring
  have hTime:time 0 τ (t/τ)=t:=by
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hFrozen (h:Fin 2):F h=HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.lower q L n ε (μ h)) (t/τ) (m h):=by
    funext z
    dsimp only [HierarchyNormalizedRemoteSplit.centered]
    rw [hTime,hMean h,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  refine ⟨hMom,hMean,hTime,hFrozen,hF0,hFAbs,hFDiff,?_⟩
  intro hn0
  subst n
  simp [HierarchyNormalizedRemoteSplit.lower]
  rfl

private theorem all_prefix_from_donors
    {q L T δ κ Λ J R M C τStar:ℝ} {hκ:0<κ}
    {H:Fin 2→ℝ} {N:Fin 2→ℕ} {n:ℕ}
    (_hT:0<T) (hTH:∀h,T≤H h) (hq:3≤q) (hL:Real.log 8≤L)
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
    AllPrefixLowerFieldData q L T κ Λ τStar ε μ n G:=by
  intro j hj
  exact centered_from_donors _hT hTH hq hL hScale hδ hδmax hMargin
    (fun h=>hj.trans (hnN h)) (fun k=>hη (k.castLE hj)) ε hε hflow μ μ0
    htr h1 hTop hpos hmass hcarrier (fun k=>G (k.castLE hj))
    (fun k l=>hDonor (k.castLE hj) l)

def SelectedPrefixLowerFieldCapability (Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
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
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G

private theorem strengthen {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64)
    {ε ηQuiet:ℝ} (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedLowerGraphMaximumCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedPrefixLowerFieldCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedPrefixLowerFieldCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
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
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hRows:AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G:=
    all_prefix_from_donors hT (fun _=>hEnd) hq hNumeric.1 hNumeric.2.1 hδ.le hδmax hMargin
      (fun _=>hn.le) (fun k=>(hNumeric.2.2.1 k).2.2.le)
      strength (fun i=>by fin_cases i <;> norm_num [strength])
      (fun h=>(hTransport h).1) μ μ0 (fun h k _ i=>(hTransport h).2.1 k i)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.2)
      hCarrier G hG.1.1.1.1
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2,hRows⟩

private theorem forget {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedPrefixLowerFieldCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedLowerGraphMaximumCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedLowerGraphMaximumCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1⟩)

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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  apply (HierarchyQuietSelectedLowerGraphMaximumC1.exists_constants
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
  have hGraphMaximum:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen hq hδ hδmax degrees hNumeric hQuiet hTop.2.1 hGraphMaximum
  exact ⟨hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope,hCurrentPatch,hQuietStable,forget hNew,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedPrefixLowerFieldC1
