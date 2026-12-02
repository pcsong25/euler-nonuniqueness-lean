import EulerLean.Patch.PhysicalTriggeredQuietUpperDifferenceC1
import EulerLean.Patch.ActualReceiverModelPoleChangeC1
import EulerLean.Scales.SourceUpperGradientEnvelope

/-! The full signed upper-gradient expansion (5.3) at the true two
receiver means and the actual donor mean. The source-sized error in
(5.4) retains the outgoing section's discrepancy allowance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UpperGradientMaterialMeans
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 KernelGradient RemoteGradient
open MatchedOutgoingPhysicalGradient PhysicalTriggeredQuietUpperDifference PhysicalNeutralGradientTails
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open ActualReceiverMeanFixedEpsilonDipoleHelper ActualReceiverMeanMomentOriginWeightedHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The coefficient depends on the selected orbit and stopped-family
constants, before the index, scale and observation time. -/
def gradientCoefficient (K Cp Cg Cgeometry CI CB C₀ : ℝ) : ℝ :=
  SourceUpperGradientEnvelope.coefficient (19200*K^2+2048*Cp*(5*K+1)) ((6*K+10)*Cg+2*Cp)
    (1024*fullAgeConstant Cgeometry K*Real.exp 64) CI CB impulseConstant costConstant C₀

/-- The factors multiplying the common time polynomial. The first
argument E records the allowance in the actual outgoing comparison. -/
def errorSize (q L E s : ℝ) (k : ℕ) : ℝ :=
  let r := timeRatio q L k
  let σ := sigma q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let G := radialRatio L (k+1)^(2*nu q)
  let H := radialRatio L k^(nu q-3)*G
  E+r+tau q L k*h L^beta q+(positionRatio q L k)^2+G+(positionRatio q L k)^2*H+
    (1+(σ+(γ/σ)*s))/D q L k

private theorem true_mean (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    SourceMeanCenter.center μ t = SourceRigidResidual.mean (fun i => center (μ i t)) := by
  simp only [SourceMeanCenter.center,SourceMeanCenter.mean,ClusterCorrectedTransport.centers,
    SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

private theorem nominal_le {q L dext : ℝ} {k : ℕ} (hL : 0 < L) (hg : 0 < dext)
    (hb : (Gamma q L (k+1)/Gamma q L k)^2/dext^4 ≤ 16*epsilon q L k) :
    D q L k ≤ 2*dext := by
  let γ := Gamma q L (k+1)/Gamma q L k
  have hγ : 0 < γ := div_pos (Gamma_pos q L _) (Gamma_pos q L _)
  have hd := D_pos hL q k
  have hRatio : sigma q L k^(2*beta q)=γ^2 := by
    dsimp only [γ]
    rw [Gamma_succ_div_Gamma,show 2*beta q=beta q*2 by ring,Real.rpow_mul (sigma_pos q L k).le,Real.rpow_two]
  have he : epsilon q L k=γ^2/(D q L k)^4 := by rw [epsilon,hRatio,zpow_neg,zpow_ofNat]; rfl
  change γ^2/dext^4 ≤ 16*epsilon q L k at hb
  rw [he,←mul_div_assoc] at hb
  have hh := (div_le_div_iff₀ (pow_pos hg 4) (pow_pos hd 4)).mp hb
  apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hγ)
  exact hh.trans_eq (by ring)

private theorem line_bounds {q L δ : ℝ} {k : ℕ} (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (Z x y : Plane) (hx : x ∈ Metric.closedBall (Z+(R L k:Plane)) (δ*R L k))
    (hy : y ∈ Metric.closedBall (Z+(R L (k+1):Plane)) (δ*R L (k+1))) :
    D q L k/2 ≤ ‖(d q L k)⁻¹ • (x-y)‖ ∧ ‖(d q L k)⁻¹ • (x-y)‖ ≤ 2*D q L k := by
  let A := R L k
  let B := R L (k+1)
  have hA : 0 < A := R_pos L _
  have hB : 0 < B := R_pos L _
  have hBA : B ≤ A/8 := StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k)
  have hdiff : 0 ≤ A-B := by linarith only [hA,hBA]
  have hx' : ‖x-(Z+(A:Plane))‖ ≤ δ*A := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
  have hy' : ‖(Z+(B:Plane))-y‖ ≤ δ*B := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hy
  have hMid : ‖(Z+(A:Plane))-(Z+(B:Plane))‖ = A-B := by
    rw [add_sub_add_left_eq_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hdiff]
  have hU : ‖x-y‖ ≤ 2*(A-B) := by
    have hh : x-y=(x-(Z+(A:Plane)))+((Z+(A:Plane))-(Z+(B:Plane)))+((Z+(B:Plane))-y) := by abel
    apply (congrArg norm hh).le.trans
    apply (norm_add_le _ _).trans
    have ht := norm_add_le (x-(Z+(A:Plane))) ((Z+(A:Plane))-(Z+(B:Plane)))
    rw [hMid] at ht
    linarith only [ht,hx',hy',mul_le_mul_of_nonneg_right hδmax hA.le,
      mul_le_mul_of_nonneg_right hδmax hB.le,hBA,hA]
  have hLo := StoppedHierarchySeparation.ordered_ball_gap hδ hδmax hA.le hB.le hBA Z x y
    (Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ hA.le]) hx)
    (Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ hB.le]) hy)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (d_pos q L k).le)]
  change (A-B)/d q L k/2 ≤ _ ∧ _ ≤ 2*((A-B)/d q L k)
  constructor
  · calc
      _ = (d q L k)⁻¹*((A-B)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hLo,hB]) (inv_nonneg.mpr (d_pos q L k).le)
  · exact (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr (d_pos q L k).le)).trans_eq (by ring)

/-- The signed strain difference at the two receiver means. The reference
quadrupole uses the actual donor-to-receiver line and the isolated orbit
at the donor rotation fixed on entry. -/
def Expansion (q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ v : ℝ) : Prop :=
  let n := k+1
  let τD := tau q L n
  let τR := tau q L k
  let r := timeRatio q L k
  let γ := Gamma q L n/Gamma q L k
  let t := time te τD v
  let s := r*v
  let s₀ := te/τR
  let c := fun j => SourceRigidResidual.mean (fun i => center (μ j i t))
  let XT := c k
  let XQ := SourceRigidResidual.mean (fun i => center (μQ k i t))
  let X := (d q L k)⁻¹ • (XT-c n)
  let UT := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t
  let G := τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)
  let Q := thirdContraction X (γ^2 • ReceiverCoefficient.actualMoment u r θ s)
  D q L k/2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2*D q L k ∧
  HasFDerivAt UT (fderiv ℝ UT XT) XT ∧ HasFDerivAt UQ (fderiv ℝ UQ XQ) XQ ∧
  ∃ remainder : Plane →L[ℝ] Plane, G=Q+remainder ∧
    ‖remainder‖ ≤ gradientCoefficient K Cp Cg Cgeometry CI CB C₀*epsilon q L k*
      (1+s₀+s)^6*errorSize q L E s k

/-- Estimate the signed difference of the true upper fields about the
actual line joining the two triggered material means. Each current tail is
queried on its own history at the same physical time. -/
theorem on_stage {q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hk : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*h L^beta q < δ)
    (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hS : 0 < S)
    (hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (hK : 0 ≤ K) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hE : (eta q L (k+1))^2 ≤ E) (hE1 : E ≤ 1)
    (hCI : 0 ≤ CI) (hCB : 0 ≤ CB) (p : Parameters q L B N) (u : ℝ → VortexState) (ha : a < 0)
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
    ∀ v ∈ Icc (0:ℝ) S,
      let t := time te τD v
      DeepEstimate q L CI CB t N k μ (SourceRigidResidual.mean (fun i => center (μ k i t))) →
      QuietEstimate q L t N k μQ → Expansion q L E K Cp Cg Cgeometry CI CB C₀ te N k μ μQ u θ v := by
  dsimp only [Expansion]
  intro hStage hMacro v hv hDeep hQuiet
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
  let XT := c k
  let XQ := SourceRigidResidual.mean (fun i => center (μQ k i t))
  let Z := TransportedCanonicalReference.reference T Ω t
  let γ := Gamma q L n/Gamma q L k
  let σ := sigma q L k
  let ext := CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μ n) te t
  let z := dR⁻¹ • XT-dR⁻¹ • ext
  let X := dR⁻¹ • (XT-c n)
  let M := γ^2 • ReceiverCoefficient.actualMoment u r θ s
  let Q := thirdContraction X M
  let Qext := thirdContraction z M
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
  have hLine := line_bounds (q:=q) hL hδ.le hδmax Z XT (c n) (hBall k hkn) (hBall n hk)
  have hXT : XT ∈ Metric.closedBall (Z+(R L k:Plane)) (2*δ*R L k) := Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_nonneg hδ.le (R_pos L k).le]) (hBall k hkn)
  have hRows := triggered_donor_rows p (u 0) he ψ hk ht1
  have hp := signed_difference_at_closed_stage hk hL hStage v hv XT XQ hXT
    (Metric.mem_closedBall_self (mul_nonneg (by norm_num) hdR.le))
    (fun i => (hRows i).1) (fun i => (hRows i).2) hDeep hQuiet
  refine ⟨hLine.1,hLine.2,hp.1.differentiableAt.hasFDerivAt,hp.2.1,G-Q,by abel,?_⟩
  obtain ⟨_,_,_,_,hPole⟩ := ActualReceiverModelPoleChangeHelper.weighted_model_pole_at_mean (lambda:=1) zero_lt_one
  have hPW := hPole (U:=s) hT hT1 hq hL hScale hδ hδmax hSmall hta hS hk p ha hSource he ψ sout hsout
    hEnd hs hUS hCg hE1 (Circle.exp θ) hStage.1 hStage.2.1 hMacro (fun _ => 1)
    (integrableOn_const measure_Icc_lt_top.ne) (Eventually.of_forall (fun _ => by norm_num))
  have hPM := hPW.2 θ rfl
  have hC₀ := hPM.1
  have hPC := (hPM.2.2.1 s ⟨hs,le_rfl⟩).2.2.2
  have hxEq : meanObserver q L k μ te s=XT := by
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
  have hShift : ‖Qext-Q‖/ε ≤ 36864*δ*radialRatio L k*(C₀*r+4*s) := by
    change ActualReceiverModelPoleChangeHelper.modelPoleQuotient T q L k Ω μ u θ te s ≤ _ at hPC
    unfold ActualReceiverModelPoleChangeHelper.modelPoleQuotient at hPC
    rw [hxEq,hcEq,hClock] at hPC
    dsimp only [Qext,Q,X]
    rw [smul_sub]
    exact hPC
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
  change ‖G-thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg ((Circle.exp θ : Circle):Plane)) s)‖/ε ≤
    16*(Ca*x/‖z‖*((r+s)+r*(eta q L n)^2)+6*Cm*(E*(r+s)+320*A*(r*s+s^2))+
      Ci*Bn*(r*(t/τR)+(t/τR)^2))+(32*(CI*Bn*Hd*(rd*(t/τR)+(t/τR)^2))+192*(CB*Dd*(rd+t/τR)))+
      (32*(impulseConstant*Bn*(r*(t/τR)+(t/τR)^2))+192*(costConstant*r)) at hOp
  rw [hAngle,hAge] at hOp
  have hExt := (hStage.2.2 v hv XT hXT).2.2.2
  have hNorm := nominal_le hLL hExt.1 hExt.2.1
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
  have hPay := SourceUpperGradientEnvelope.bound (A:=A) (B:=Bn) (s₀:=s₀) (s:=s) (x:=x) (Dext:=‖z‖)
    hr.le hr1 hrd1 (mul_nonneg hτR.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _) hGG hHH
    ((sq_nonneg _).trans hE) (hE.trans hE1) (add_nonneg (sigma_pos q L k).le
      (mul_nonneg (div_nonneg (div_nonneg (Gamma_pos q L _).le (Gamma_pos q L _).le) (sigma_pos q L k).le) hs))
    (D_pos hLL q k) hNorm hR.le hRadR (hδmax.trans (by norm_num)) (div_nonneg hte hτR.le) hs
    (show 0 ≤ Ca by dsimp only [Ca]; positivity) (show 0 ≤ Cm by dsimp only [Cm]; positivity)
    (show 0 ≤ Ci by dsimp only [Ci]; positivity) hCI hCB
    (show 0 ≤ impulseConstant by dsimp only [impulseConstant]; positivity)
    (show 0 ≤ costConstant by norm_num [costConstant]) hC₀
  have hSum : ‖G-Q‖/ε ≤ ‖G-Qext‖/ε+‖Qext-Q‖/ε := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub G Qext Q) hε.le
  have hPaid : ‖G-Q‖/ε ≤ gradientCoefficient K Cp Cg Cgeometry CI CB C₀*(1+s₀+s)^6*errorSize q L E s k :=
    (hSum.trans (add_le_add hOp hShift)).trans hPay
  exact ((div_le_iff₀ hε).mp hPaid).trans_eq (by ring)

end EulerLean.Patch.UpperGradientMaterialMeans
