import EulerLean.Patch.UpperGradientMaterialMeans

/-! Printed41/45: nearby receivers with the SAME material-center-line
signed quadrupole. Observer displacement is paid separately in fixed epsilon.
The quiet observing ball keeps its actually proved radius2d. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NearbyReceiverMaterialQuadrupole
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 KernelGradient RemoteGradient
open MatchedOutgoingPhysicalGradient PhysicalTriggeredQuietUpperDifference PhysicalNeutralGradientTails
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open ActualReceiverMeanFixedEpsilonDipoleHelper ActualReceiverMeanMomentOriginWeightedHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

private theorem true_mean (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    SourceMeanCenter.center μ t = SourceRigidResidual.mean (fun i => center (μ i t)) := by
  simp only [SourceMeanCenter.center,SourceMeanCenter.mean,ClusterCorrectedTransport.centers,
    SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

/-- The half-distance guard is derived from the actual physical macro
margin and true exterior pole distance, before using the proved450 API. -/
private theorem nearby_model {q L K aRef C₀ Cobs δ Dext : ℝ} {k : ℕ} {u : ℝ → VortexState}
    (hL : 0 < L) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u)
    (hC₀ : 0 ≤ C₀) (hCobs : 0 ≤ Cobs) (hδmax : δ ≤ 1/64)
    (hMargin : Cobs*d q L k ≤ δ*R L k) (hD : 0 < Dext)
    (hLow : R L k/2 ≤ Dext*d q L k) {x w : Plane} (hx : ‖x‖=Dext) (hw : ‖w‖≤Cobs)
    (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let γ := Gamma q L (k+1)/Gamma q L k
    let r := timeRatio q L k
    let M := γ^2 • ReceiverCoefficient.actualMoment u r θ s
    x ≠ 0 ∧ x-w ≠ 0 ∧
      ‖thirdContraction (x-w) M-thirdContraction x M‖/epsilon q L k ≤
        12288*(Cobs/D q L k)*(C₀*r+4*s) := by
  have hd := d_pos q L k
  have hδR := mul_le_mul_of_nonneg_right hδmax (R_pos L k).le
  have hHalf : Cobs ≤ Dext/2 := le_of_mul_le_mul_right (by nlinarith only [hMargin,hδR,hLow,(R_pos L k).le]) hd
  have hNom : D q L k ≤ 2*Dext := by
    rw [Scales.D]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hLow,(R_pos L (k+1)).le]
  have hDnom := D_pos hL q k
  have h := ActualReceiverModelPoleChangeHelper.normalized_actual_model hL hSource hD hx (hw.trans hHalf) hLow θ hs
  dsimp only at h ⊢
  have hFrac : ‖w‖/Dext ≤ 2*Cobs/D q L k := by
    apply (div_le_div_of_nonneg_right hw hD.le).trans
    apply (div_le_div_iff₀ hD hDnom).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hNom hCobs]
  have hA : 0 ≤ C₀*timeRatio q L k+4*s := add_nonneg
    (mul_nonneg hC₀ (timeRatio_pos q L k).le) (mul_nonneg (by norm_num) hs)
  refine ⟨h.1,h.2.1,?_⟩
  rw [norm_sub_rev] at h
  exact h.2.2.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFrac (by norm_num : (0:ℝ)≤6144)) hA).trans_eq (by ring))

/-- Actual signed field difference at nearby observers, with the model
still evaluated on the SAME material center line. -/
def NearbyExpansion (q L E K Cp Cg Cgeometry CI CB C₀ Cobs te : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ v : ℝ) (XT XQ : Plane) : Prop :=
  let n := k+1
  let τD := tau q L n
  let τR := tau q L k
  let r := timeRatio q L k
  let γ := Gamma q L n/Gamma q L k
  let t := time te τD v
  let s := r*v
  let s₀ := te/τR
  let c := fun j => SourceRigidResidual.mean (fun i => center (μ j i t))
  let X := (d q L k)⁻¹ • (c k-c n)
  let UT := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t
  let G := τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)
  let Q := thirdContraction X (γ^2 • ReceiverCoefficient.actualMoment u r θ s)
  X ≠ 0 ∧ HasFDerivAt UT (fderiv ℝ UT XT) XT ∧ HasFDerivAt UQ (fderiv ℝ UQ XQ) XQ ∧
  ∃ remainder : Plane →L[ℝ] Plane, G=Q+remainder ∧
    ‖remainder‖/epsilon q L k ≤
      UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀*(1+s₀+s)^6*
        UpperGradientMaterialMeans.errorSize q L E s k+
      12288*(Cobs/D q L k)*(C₀*r+4*s)

/-- Genuine current tagged geometry and a primitive numerical margin
place the nearby triggered observer in the available macroball. -/
theorem on_nearby_stage {q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB Cobs : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hk : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*h L^beta q < δ)
    (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hS : 0 < S)
    (hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (hK : 0 ≤ K) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hE : (eta q L (k+1))^2 ≤ E) (hE1 : E ≤ 1)
    (hCI : 0 ≤ CI) (hCB : 0 ≤ CB) (hCobs : 0 ≤ Cobs) (hMargin : Cobs*d q L k ≤ δ*R L k)
    (p : Parameters q L B N) (u : ℝ → VortexState) (ha : a < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ θ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) :
    let n := k+1
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let τD := tau q L n
    let te := time ta τD sout
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μ u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y = 0) →
    ∀ v ∈ Icc (0:ℝ) S, ∀ XT ∈ Metric.closedBall
      (SourceRigidResidual.mean (fun i => center (μ k i (time te τD v)))) (Cobs*d q L k),
      ∀ XQ ∈ Metric.closedBall (SourceRigidResidual.mean (fun i => center (μQ k i (time te τD v)))) (2*d q L k),
      DeepEstimate q L CI CB (time te τD v) N k μ XT → QuietEstimate q L (time te τD v) N k μQ →
      NearbyExpansion q L E K Cp Cg Cgeometry CI CB C₀ Cobs te N k μ μQ u θ v XT XQ := by
  dsimp only [NearbyExpansion]
  intro hStage hMacro v hv XT hNear XQ hXQ hDeep hQuiet
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let Ω := (e ψ).vorticity
  let τD := tau q L n
  let τR := tau q L k
  let dR := d q L k
  let te := time ta τD sout
  let r := timeRatio q L k
  let s := r*v
  let s₀ := te/τR
  let t := time te τD v
  let c := fun j => SourceRigidResidual.mean (fun i => center (μ j i t))
  let XM := c k
  let Z := TransportedCanonicalReference.reference T Ω t
  let γ := Gamma q L n/Gamma q L k
  let σ := sigma q L k
  let ext := CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μ n) te t
  let zM := dR⁻¹ • XM-dR⁻¹ • ext
  let zT := dR⁻¹ • XT-dR⁻¹ • ext
  let X := dR⁻¹ • (XM-c n)
  let M := γ^2 • ReceiverCoefficient.actualMoment u r θ s
  let Q := thirdContraction X M
  let QM := thirdContraction zM M
  let QT := thirdContraction zT M
  let UT := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t
  let G := τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)
  let ε := epsilon q L k
  have hτD := tau_pos q L n
  have hτR := tau_pos q L k
  have hdR := d_pos q L k
  have hLL := L_pos_of_log_eight_le hL
  have hε := epsilon_pos hLL q k
  have hr := timeRatio_pos q L k
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτD.le hsout)
  have hs : 0 ≤ s := mul_nonneg hr.le hv.1
  have hUS : s ≤ r*S := mul_le_mul_of_nonneg_left hv.2 hr.le
  have hClock : time te τR s=t := by
    change te+τR*((τD/τR)*v)=te+τD*v
    field_simp [show τR ≠ 0 from hτR.ne']
  have hAge : t/τR=s₀+s := by rw [←hClock]; dsimp only [time,s₀]; field_simp [show τR ≠ 0 from hτR.ne']
  have htT : t ∈ Icc (0:ℝ) T := ⟨add_nonneg hte (mul_nonneg hτD.le hv.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτD.le)).trans hEnd⟩
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT1⟩
  have hkn : k ≤ N := (Nat.le_succ k).trans hk
  obtain ⟨hF,_,_,_,_,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hNow (j : ℕ) (hj : j ≤ N) (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties zero_lt_one
    hF (hTr j i) (hTags j hj i).1 (hTags j hj i).2.1 (hTags j hj i).2.2.1 (hTags j hj i).2.2.2.1 ht1
  have hBall (j : ℕ) (hj : j ≤ N) : c j ∈ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) := by
    apply NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i => center (μ j i t))
    intro i
    have hi := hNow j hj i
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      (mul_nonneg hδ.le (R_pos L j).le) (hMacro t htT j hj i)).2.2
  have hXM : XM ∈ Metric.closedBall (Z+(R L k:Plane)) (2*δ*R L k) := Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_nonneg hδ.le (R_pos L k).le]) (hBall k hkn)
  have hXT : XT ∈ Metric.closedBall (Z+(R L k:Plane)) (2*δ*R L k) := by
    have hb := Metric.mem_closedBall.mp (hBall k hkn)
    have hn := Metric.mem_closedBall.mp hNear
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle XT XM (Z+(R L k:Plane))).trans (by linarith only [hn,hb,hMargin])
  have hRows := triggered_donor_rows p (u 0) he ψ hk ht1
  have hp := signed_difference_at_closed_stage hk hL hStage v hv XT XQ hXT hXQ
    (fun i => (hRows i).1) (fun i => (hRows i).2) hDeep hQuiet
  obtain ⟨_,_,_,_,hPole⟩ := ActualReceiverModelPoleChangeHelper.weighted_model_pole_at_mean (lambda:=1) zero_lt_one
  have hPW := hPole (U:=s) hT hT1 hq hL hScale hδ hδmax hSmall hta hS hk p ha hSource he ψ sout hsout
    hEnd hs hUS hCg hE1 (Circle.exp θ) hStage.1 hStage.2.1 hMacro (fun _ => 1)
    (integrableOn_const measure_Icc_lt_top.ne) (Eventually.of_forall (fun _ => by norm_num))
  have hPM := hPW.2 θ rfl
  have hC₀ := hPM.1
  have hPMat := hPM.2.2.1 s ⟨hs,le_rfl⟩
  have hxEq : meanObserver q L k μ te s=XM := by
    rw [meanObserver,hClock]
    exact true_mean (μ k) t
  have hcEq : donorCenter q L k μ te s=dR⁻¹ • c n := by
    unfold donorCenter
    rw [hClock]
    have hcent (i : Fin 4) : center (density dR 1 (μ n i t))=dR⁻¹ • center (μ n i t) :=
      (SourceProbabilityMoments.centroid hdR (hNow n hk i).2.1 (hMacro t htT n hk i)).2.2
    change SourceRigidResidual.mean (fun i => center (density dR 1 (μ n i t)))=_
    simp_rw [hcent]
    simp only [c,SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
    ring
  have hMat : X ≠ 0 := by
    have hh := hPMat.2.1
    change (dR⁻¹ • meanObserver q L k μ te s-donorCenter q L k μ te s) ≠ 0 at hh
    rw [hxEq,hcEq] at hh
    simpa only [X,smul_sub] using hh
  have hShift : ‖QM-Q‖/ε ≤ 36864*δ*radialRatio L k*(C₀*r+4*s) := by
    have hh := hPMat.2.2.2
    change ActualReceiverModelPoleChangeHelper.modelPoleQuotient T q L k Ω μ u θ te s ≤ _ at hh
    unfold ActualReceiverModelPoleChangeHelper.modelPoleQuotient at hh
    rw [hxEq,hcEq,hClock] at hh
    dsimp only [QM,Q,X]
    rw [smul_sub]
    exact hh
  have hPAll := ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale hδ hδmax hSmall hta hS
    hk p (u 0) he ψ sout hsout hEnd hStage.2.1 hMacro
  obtain ⟨_,_,_,_,_,hDM,hLow,_,_,_⟩ := hPAll.2.2 v hv XM hXM
  let w := dR⁻¹ • (XM-XT)
  have hw : ‖w‖ ≤ Cobs := by
    rw [show w=dR⁻¹ • (XM-XT) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hdR).le,norm_sub_rev]
    have hn : ‖XT-XM‖ ≤ Cobs*dR := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hNear
    exact (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hdR).le).trans_eq (by dsimp only [dR]; field_simp)
  have hSub : zM-w=zT := by
    dsimp only [zM,w,zT]
    rw [smul_sub,sub_sub_sub_cancel_left]
  have hNearModel := nearby_model hLL hSource hC₀ hCobs hδmax hMargin hDM hLow (x:=zM) rfl hw θ hs
  rw [hSub] at hNearModel
  have hObsPay : ‖QT-QM‖/ε ≤ 12288*(Cobs/D q L k)*(C₀*r+4*s) := hNearModel.2.2
  let Ca := 19200*K^2+2048*Cp*(5*K+1)
  let Cm := (6*K+10)*Cg+2*Cp
  let Ci := 1024*fullAgeConstant Cgeometry K*Real.exp 64
  let A := τR*h L^beta q
  let Bn := (positionRatio q L k)^2
  let Dd := radialRatio L (k+1)^(2*nu q)
  let Hd := radialRatio L k^(nu q-3)*Dd
  let rd := tau q L (k+2)/τR
  let x := σ+(γ/σ)*s
  have hAngle : ReceiverCoefficient.actualMoment u r (Complex.arg ((Circle.exp θ : Circle):Plane)) s =
      ReceiverCoefficient.actualMoment u r θ s := by simp only [ReceiverCoefficient.actualMoment,Circle.exp_arg]
  have hOp := hp.2.2.2
  change ‖G-thirdContraction zT (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg ((Circle.exp θ : Circle):Plane)) s)‖/ε ≤
    16*(Ca*x/‖zT‖*((r+s)+r*(eta q L n)^2)+6*Cm*(E*(r+s)+320*A*(r*s+s^2))+
      Ci*Bn*(r*(t/τR)+(t/τR)^2))+(32*(CI*Bn*Hd*(rd*(t/τR)+(t/τR)^2))+192*(CB*Dd*(rd+t/τR)))+
      (32*(impulseConstant*Bn*(r*(t/τR)+(t/τR)^2))+192*(costConstant*r)) at hOp
  rw [hAngle,hAge] at hOp
  have hExt := (hStage.2.2 v hv XT hXT).2.2.2
  have hNorm : D q L k ≤ 2*‖zT‖ := by
    obtain ⟨_,_,_,_,_,_,hLowT,_,_,_⟩ := hPAll.2.2 v hv XT hXT
    rw [Scales.D]
    apply (div_le_iff₀ hdR).mpr
    nlinarith only [hLowT,(R_pos L (k+1)).le]
  have hR := radialRatio_pos L k
  have hr1 : r ≤ 1 := (div_le_one hτR).mpr (HierarchyNeutralTailClock.tau_le hq hLL.le (Nat.le_succ k))
  have hrd1 : rd ≤ 1 := (div_le_one hτR).mpr (HierarchyNeutralTailClock.tau_le hq hLL.le (by omega : k ≤ k+2))
  have hRadR : radialRatio L k ≤ r := by
    change _ ≤ timeRatio q L k
    rw [timeRatio_eq_radialRatio_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hR (radialRatio_lt_one hLL k).le
      ((alpha_le_one_div_twenty_eight hq).trans (by norm_num : (1:ℝ)/28 ≤ 1))
  have hGG : 0 ≤ Dd := Real.rpow_nonneg (radialRatio_pos L _).le _
  have hHH : 0 ≤ Hd := mul_nonneg (Real.rpow_nonneg hR.le _) hGG
  have hfull : 0 ≤ fullAgeConstant Cgeometry K :=
    (by norm_num : (0:ℝ) ≤ 7).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hPay := SourceUpperGradientEnvelope.bound (A:=A) (B:=Bn) (s₀:=s₀) (s:=s) (x:=x) (Dext:=‖zT‖)
    hr.le hr1 hrd1 (mul_nonneg hτR.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _) hGG hHH
    ((sq_nonneg _).trans hE) (hE.trans hE1) (add_nonneg (sigma_pos q L k).le
      (mul_nonneg (div_nonneg (div_nonneg (Gamma_pos q L _).le (Gamma_pos q L _).le) (sigma_pos q L k).le) hs))
    (D_pos hLL q k) hNorm hR.le hRadR (hδmax.trans (by norm_num)) (div_nonneg hte hτR.le) hs
    (show 0 ≤ Ca by dsimp only [Ca]; positivity) (show 0 ≤ Cm by dsimp only [Cm]; positivity)
    (show 0 ≤ Ci by dsimp only [Ci]; positivity) hCI hCB
    (show 0 ≤ impulseConstant by dsimp only [impulseConstant]; positivity)
    (show 0 ≤ costConstant by norm_num [costConstant]) hC₀
  have hTri : ‖G-Q‖/ε ≤ (‖G-QT‖/ε+‖QT-QM‖/ε)+‖QM-Q‖/ε := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub G QT Q
    have h2 := norm_sub_le_norm_sub_add_norm_sub QT QM Q
    have hh := h1.trans (add_le_add (le_refl ‖G-QT‖) h2)
    exact (div_le_div_of_nonneg_right hh hε.le).trans_eq (by ring)
  refine ⟨hMat,hp.1.differentiableAt.hasFDerivAt,hp.2.1,G-Q,?_,?_⟩
  · rw [add_comm Q,sub_add_cancel]
  · let Rbase := 16*(Ca*x/‖zT‖*((r+s)+r*(eta q L n)^2)+6*Cm*(E*(r+s)+320*A*(r*s+s^2))+
        Ci*Bn*(r*(s₀+s)+(s₀+s)^2))+(32*(CI*Bn*Hd*(rd*(s₀+s)+(s₀+s)^2))+192*(CB*Dd*(rd+(s₀+s))))+
        (32*(impulseConstant*Bn*(r*(s₀+s)+(s₀+s)^2))+192*(costConstant*r))
    change ‖G-QT‖/ε ≤ Rbase at hOp
    have hCore : Rbase+36864*δ*radialRatio L k*(C₀*r+4*s) ≤
        UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀*(1+s₀+s)^6*
          UpperGradientMaterialMeans.errorSize q L E s k := hPay
    have hFinal := hTri.trans (add_le_add (add_le_add hOp hObsPay) hShift)
    exact (hFinal.trans_eq (show (Rbase+12288*(Cobs/D q L k)*(C₀*r+4*s))+
      36864*δ*radialRatio L k*(C₀*r+4*s)=(Rbase+36864*δ*radialRatio L k*(C₀*r+4*s))+
      12288*(Cobs/D q L k)*(C₀*r+4*s) from add_right_comm _ _ _)).trans
      (add_le_add hCore (le_refl _))

end EulerLean.Patch.NearbyReceiverMaterialQuadrupole
