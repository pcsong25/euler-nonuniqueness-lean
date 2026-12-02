import EulerLean.Patch.UpperGradientMaterialMeans
import EulerLean.Patch.SelectedCurrentAdjacentRadialC1

/-! Freeze the signed quadrupole on the actual moving donor-to-receiver
line at its original physical direction and distance, as on printed p.56.
The estimate retains both the radial and angular variation of the tensor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialLineQuadrupole
open Set MeasureTheory Euler Vortex ConfigurationField Scales RemoteGradient ReceiverCoefficient
open KernelGradient CorrectedEnergyStatic SourceNormalizationJetsC1 SelectedCurrentAdjacentLineHelper
open KernelGradientCancellation SignedMoment CurrentWeightedDifferenceIntegral
open scoped ENNReal

/-- The signed Taylor term at the current triggered material means. Here s
is in receiver units, including when the original physical entry is later
than time zero. -/
def moving (q L tin : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ s : ℝ) : Plane →L[ℝ] Plane :=
  let t := time tin (tau q L k) s
  let c := fun j => SourceRigidResidual.mean (fun i => center (μ j i t))
  let X := (d q L k)⁻¹ • (c k-c (k+1))
  let γ := Gamma q L (k+1)/Gamma q L k
  thirdContraction X (γ^2 • actualMoment u (timeRatio q L k) θ s)

/-- Absolute motion of the signed tensor relative to the original real
line, in units of the fixed receiver epsilon. -/
def freezingError (q L tin : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (θ s : ℝ) : ℝ :=
  ‖moving q L tin k μ u θ s-epsilon q L k • B (actualMoment u (timeRatio q L k) θ s)‖/epsilon q L k

private theorem mean_eq (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    SourceMeanCenter.mean (fun i => TransportMoment.centroid (μ i)) t=
      SourceRigidResidual.mean (fun i => center (μ i t)) := by
  simp only [SourceMeanCenter.mean,TransportMoment.centroid,CorrectedEnergyStatic.center,SourceRigidResidual.mean,Vortex.centroid,
    Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

private theorem fixed_tensor {q L : ℝ} (k : ℕ) (hL : 0 < L) (M : Plane →L[ℝ] Plane) :
    let γ := Gamma q L (k+1)/Gamma q L k
    thirdContraction (D q L k : Plane) (γ^2 • M)=epsilon q L k • B M := by
  dsimp only
  rw [thirdContraction_real_distance _ (D_pos hL _ _).ne', B_smul,smul_smul]
  congr 1
  rw [epsilon,Gamma_succ_div_Gamma,show 2*beta q=beta q*2 by ring,Real.rpow_mul (sigma_pos q L k).le,
    Real.rpow_two,zpow_neg,zpow_ofNat]
  ring

/-- Pay the phase and radial displacement together under the actual
adjacent-line estimate, all the way from its physical-zero anchor. -/
theorem at_time {q L T tin S δ ap K a C₀ : ℝ} {k N : ℕ} {Ω : ℝ → Plane → ℝ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState} (hL : Real.log 8 ≤ L) (hδ : δ ≤ 1/64)
    (htin : 0 ≤ tin) (hC₀ : 0 ≤ C₀) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hLine : CurrentAdjacentData q L δ ap T tin S k N Ω μ) (θ s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
    let r := timeRatio q L k
    let age := tin/tau q L k+s
    let A := tau q L k*h L^beta q+positionRatio q L k
    let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    freezingError q L tin k μ u θ s ≤ 6144*C*age*A*(C₀*r+4*s) := by
  dsimp only
  let τ := tau q L k
  let dR := d q L k
  let t := time tin τ s
  let r := timeRatio q L k
  let gap := R L k-R L (k+1)
  let Dn := D q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let c := fun j => SourceMeanCenter.mean (fun i : Fin 4 => TransportMoment.centroid (μ j i)) t
  let g := c k-c (k+1)
  let z := gap⁻¹ • g
  let X := dR⁻¹ • g
  let M := γ^2 • actualMoment u r θ s
  have hL0 := L_pos_of_log_eight_le hL
  have hd := d_pos q L k
  have hD : 0 < Dn := D_pos hL0 q k
  have hGap : 0 < gap := hLine.1.1
  have hAt : s ∈ Icc (-(tin/τ)) S := ⟨(neg_nonpos.mpr (div_nonneg htin (tau_pos q L k).le)).trans hs.1,hs.2⟩
  have hNear : ‖z-1‖ ≤ 3*δ := (hLine.2.2.2 s hAt).1
  have hShift := hLine.1.2.2.2.2.2.2.2.1 s hAt
  have hX : X=Dn • z := by
    dsimp only [X,z,Dn,D,dR,gap]
    rw [smul_smul]
    congr 1
    field_simp [show R L k-R L (k+1) ≠ 0 from hGap.ne']
  have hReal : (Dn:Plane)=Dn • (1:Plane) := by simp [Complex.real_smul]
  have hDis : ‖(Dn:Plane)-X‖=Dn*‖z-1‖ := by
    rw [hReal,hX,←smul_sub,norm_smul,Real.norm_of_nonneg hD.le,norm_sub_rev]
  have hB : ‖(Dn:Plane)-X‖ ≤ Dn/2 := by
    rw [hDis]
    calc
      _ ≤ Dn*(1/2) := mul_le_mul_of_nonneg_left (by linarith only [hNear,hδ]) hD.le
      _ = _ := by ring
  have hLow : R L k/2 ≤ Dn*dR := by
    have hRadius := StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k)
    have he : Dn*dR=gap := div_mul_cancel₀ _ hd.ne'
    rw [he]
    dsimp only [gap]
    linarith only [hRadius,(R_pos L k).le]
  have hNorm : ‖(Dn:Plane)‖=Dn := by rw [Complex.norm_real,Real.norm_of_nonneg hD.le]
  obtain ⟨_,_,hh⟩ := ActualReceiverModelPoleChangeHelper.normalized_actual_model (k:=k) (x:=(Dn:Plane))
    (v:=(Dn:Plane)-X) hL0 hSource hD hNorm hB hLow θ hs.1
  rw [sub_sub_cancel,hDis,mul_div_cancel_left₀ _ hD.ne'] at hh
  have hc (j : ℕ) : c j=SourceRigidResidual.mean (fun i => center (μ j i t)) := mean_eq (μ j) t
  have hMove : moving q L tin k μ u θ s=thirdContraction X M := by
    dsimp only [moving,X,M,g]
    rw [hc k,hc (k+1)]
  change ‖moving q L tin k μ u θ s-epsilon q L k • B (actualMoment u r θ s)‖/epsilon q L k ≤ _
  rw [hMove,←fixed_tensor k hL0,norm_sub_rev]
  apply hh.trans
  have hLen : 0 ≤ C₀*r+4*s := add_nonneg (mul_nonneg hC₀ (timeRatio_pos q L k).le) (mul_nonneg (by norm_num) hs.1)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hShift (by norm_num : (0:ℝ) ≤ 6144)) hLen).trans_eq (by ring)

/-- The isolated orbit supplies continuity of the signed second moment on the receiver interval. -/
theorem moment_continuous {a K C₀ r S : ℝ} {u : ℝ → VortexState} (ha : a < 0) (hr : 0 < r)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u) (θ : ℝ) :
    ContinuousOn (actualMoment u r θ) (Icc (0:ℝ) S) := by
  have hu : ContinuousOn (fun s : ℝ => u (s/r)) (Icc (0:ℝ) S) :=
    (show ContinuousOn u (Ioi a) from fun v hv => (hSource.1 v hv).2.continuousAt.continuousWithinAt).comp
      (continuous_id.div_const r).continuousOn (fun _ hs => ha.trans_le (div_nonneg hs.1 hr.le))
  have hc (i : Fin 4) : ContinuousOn (fun s => centralState (u (s/r)).1 (u (s/r)).2 i) (Icc (0:ℝ) S) := by
    fin_cases i
    · simpa [centralState,CenteredGeometry.points,Function.comp_def] using hu.fst
    · simp [centralState,CenteredGeometry.points]
      exact hu.fst.neg
    · simpa [centralState,CenteredGeometry.points,Function.comp_def] using hu.snd
    · simp [centralState,CenteredGeometry.points]
      exact hu.snd.neg
  let v := fun (i : Fin 4) s => rotation (Circle.exp θ) (centralState (u (s/r)).1 (u (s/r)).2 i)
  have hv (i : Fin 4) : ContinuousOn (fun s => tensor (v i s) (v i s)) (Icc (0:ℝ) S) :=
    ((InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id).comp_continuousOn
      ((rotation (Circle.exp θ) : Plane →L[ℝ] Plane).continuous.comp_continuousOn (hc i))
  change ContinuousOn (fun s => r • secondMoment (fun i => v i s)) (Icc (0:ℝ) S)
  simp_rw [secondMoment_eq]
  exact (((hv 0).add (hv 1)).sub (hv 2) |>.sub (hv 3)).const_smul r

/-- The full fixed-epsilon normalized price of freezing the tensor on the
physical-zero line is integrable against the actual exponential weight.
Its bound is linear in the earlier physical age in receiver units. -/
theorem weighted {lam : ℝ} (hlam : 0 < lam) : ∃ W > 0, ∀ {q L T tin S δ ap K a C₀ : ℝ} {k N : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState},
    3 ≤ q → Real.log 8 ≤ L → 0 < ap → δ ≤ 1/64 → 0 ≤ tin → 0 ≤ S → a < 0 → 0 ≤ C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u →
    CurrentAdjacentData q L δ ap T tin S k N Ω μ → ∀ (θ : ℝ) (b : ℝ → ℝ),
    Integrable b ((volume : Measure ℝ).restrict (Icc 0 S)) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
      let g := freezingError q L tin k μ u θ
      let A := tau q L k*h L^beta q+positionRatio q L k
      let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
      ContinuousOn g (Icc (0:ℝ) S) ∧ Integrable g ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s => weight b s*g s) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      (∫ s in 0..S, weight b s*g s) ≤ W*C*(C₀+4)*(1+tin/tau q L k)*A := by
  obtain ⟨W,hW,hWgt⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  refine ⟨24576*W,by positivity,?_⟩
  intro q L T tin S δ ap K a C₀ k N Ω μ u hq hL hap hδ htin hS ha hC₀ hSource hLine θ b hb hlower
  dsimp only
  let τ := tau q L k
  let dR := d q L k
  let s₀ := tin/τ
  let r := timeRatio q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let gap := R L k-R L (k+1)
  let Dn := D q L k
  let c := fun j t => SourceMeanCenter.mean (fun i : Fin 4 => TransportMoment.centroid (μ j i)) t
  let z := fun s => gap⁻¹ • (c k (time tin τ s)-c (k+1) (time tin τ s))
  let X := fun s => dR⁻¹ • (c k (time tin τ s)-c (k+1) (time tin τ s))
  let E := freezingError q L tin k μ u θ
  let M := fun s => γ^2 • actualMoment u r θ s
  let coef := fun s => -3*Complex.I*star ((M s) 1+Complex.I*((M s) Complex.I))
  let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let A := τ*h L^beta q+positionRatio q L k
  have hτ := tau_pos q L k
  have hL0 := L_pos_of_log_eight_le hL
  have hD : 0 < Dn := D_pos hL0 q k
  have hs₀ : 0 ≤ s₀ := div_nonneg htin hτ.le
  have hGap : 0 < gap := hLine.1.1
  have hr : 0 < r := timeRatio_pos q L k
  have hr1 : r ≤ 1 := (div_le_one hτ).mpr (HierarchyNeutralTailClock.tau_le hq hL0.le (Nat.le_succ _))
  have hSub : Icc (0:ℝ) S ⊆ Icc (-s₀) S := Icc_subset_Icc (neg_nonpos.mpr hs₀) le_rfl
  have hX (s : ℝ) : X s=Dn • z s := by
    dsimp only [X,z,Dn,D,dR,gap]
    rw [smul_smul]
    congr 1
    field_simp [show R L k-R L (k+1) ≠ 0 from hGap.ne']
  have hXC : ContinuousOn X (Icc (0:ℝ) S) := ((hLine.1.2.2.2.2.1.mono hSub).const_smul Dn).congr (fun s _ => hX s)
  have hX0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : X s ≠ 0 := by
    rw [hX]
    exact smul_ne_zero hD.ne' (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hLine.2.2.2 s (hSub hs)).2))
  have hMC : ContinuousOn M (Icc (0:ℝ) S) := (moment_continuous ha hr hSource θ).const_smul (γ^2)
  have hCoef : ContinuousOn coef (Icc (0:ℝ) S) := (((hMC.clm_apply continuousOn_const).add
    ((hMC.clm_apply continuousOn_const).const_mul Complex.I)).star).const_mul (-3*Complex.I)
  have hMoving (s : ℝ) : moving q L tin k μ u θ s=thirdContraction (X s) (M s) := by
    dsimp only [moving,X,M,c]
    rw [mean_eq,mean_eq]
  have hEq (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : E s=
      ‖(star (X s))⁻¹^4-(star (Dn:Plane))⁻¹^4‖*‖coef s‖/epsilon q L k := by
    dsimp only [E,freezingError]
    rw [hMoving,←fixed_tensor k hL0,thirdContraction_eq_antiLinear (hX0 s hs),
      thirdContraction_eq_antiLinear (Complex.ofReal_ne_zero.mpr hD.ne'),←antiLinear_sub,←sub_mul,norm_antiLinear,norm_mul]
  have hPow : ContinuousOn (fun s => (star (X s))⁻¹^4) (Icc (0:ℝ) S) :=
    (hXC.star.inv₀ (fun s hs => star_ne_zero.mpr (hX0 s hs))).pow 4
  have hEC : ContinuousOn E (Icc (0:ℝ) S) :=
    (((hPow.sub (continuousOn_const (c:=(star (Dn:Plane))⁻¹^4))).norm.mul hCoef.norm).div_const (epsilon q L k)).congr hEq
  have hw := hWgt (s0:=1) (r:=0) hS zero_le_one le_rfl zero_le_one b hb hlower
  have hI : Integrable (fun s => weight b s*E s) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    (hw.1.mul hEC).integrableOn_compact isCompact_Icc
  refine ⟨hEC,hEC.integrableOn_compact isCompact_Icc,hI,?_⟩
  have hPolyI : Integrable (fun s => weight b s*(1+s)^2) ((volume : Measure ℝ).restrict (Icc 0 S)) := by
    simpa only [zero_mul,zero_add] using hw.2.2.1
  have hPoly : (∫ s in 0..S, weight b s*(1+s)^2) ≤ 4*W := by
    simpa only [zero_mul,zero_add,show (1+(1:ℝ))^2=4 by norm_num,mul_comm W 4] using hw.2.2.2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (positionRatio_pos q L k).le
  let coeff := 6144*C*(C₀+4)*(1+s₀)*A
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hMajor (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : weight b s*E s ≤ coeff*(weight b s*(1+s)^2) := by
    have hh := at_time hL hδ htin hC₀ hSource hLine θ s hs
    have ha0 : 0 ≤ s₀+s := add_nonneg hs₀ hs.1
    have ha1 : s₀+s ≤ (1+s₀)*(1+s) := by nlinarith only [mul_nonneg hs₀ hs.1]
    have hm0 : 0 ≤ C₀*r+4*s := add_nonneg (mul_nonneg hC₀ hr.le) (mul_nonneg (by norm_num) hs.1)
    have hm1 : C₀*r+4*s ≤ (C₀+4)*(1+s) := by nlinarith only [mul_le_mul_of_nonneg_left hr1 hC₀,mul_nonneg hC₀ hs.1]
    have hh1 := mul_le_mul ha1 hm1 hm0 (mul_nonneg (by linarith only [hs₀]) (by linarith only [hs.1]))
    change E s ≤ 6144*C*(s₀+s)*A*(C₀*r+4*s) at hh
    have hE : E s ≤ coeff*(1+s)^2 := hh.trans (by
      calc
        _ = (6144*C*A)*((s₀+s)*(C₀*r+4*s)) := by ring
        _ ≤ (6144*C*A)*(((1+s₀)*(1+s))*((C₀+4)*(1+s))) := mul_le_mul_of_nonneg_left hh1 (by positivity)
        _ = _ := by dsimp only [coeff]; ring)
    have hw0 : 0 ≤ weight b s := (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hE hw0).trans_eq (by ring)
  have hInt := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hPolyI).const_mul coeff) hMajor
  rw [intervalIntegral.integral_const_mul] at hInt
  exact (hInt.trans (mul_le_mul_of_nonneg_left hPoly hcoeff)).trans_eq (by dsimp only [coeff,C,A,τ,s₀]; ring)

end EulerLean.Patch.MaterialLineQuadrupole
