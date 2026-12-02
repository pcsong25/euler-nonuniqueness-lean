import EulerLean.Patch.NearbyReceiverMaterialQuadrupole
import EulerLean.Vortex.SourceShapeProjection
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Printed52–54: integrate the SAME two actual upper fields about their
own material means. The material-line signed tensor and full age are fixed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NonlinearCenteredUpperComparison
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 KernelGradient RemoteGradient
open MatchedOutgoingPhysicalGradient PhysicalNeutralGradientTails NearbyReceiverMaterialQuadrupole
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open ActualReceiverMeanFixedEpsilonDipoleHelper ActualReceiverMeanMomentOriginWeightedHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

def centeredDifference (d τ : ℝ) (UT UQ : Plane → Plane) (cT cQ : Plane) (y : Plane) : Plane :=
  (τ/d) • ((UT (cT+d • y)-UT cT)-(UQ (cQ+d • y)-UQ cQ))

private theorem centered_derivative {d τ : ℝ} (hd : 0 < d)
    (UT UQ : Plane → Plane) (cT cQ y : Plane)
    (hT : HasFDerivAt UT (fderiv ℝ UT (cT+d • y)) (cT+d • y))
    (hQ : HasFDerivAt UQ (fderiv ℝ UQ (cQ+d • y)) (cQ+d • y)) :
    HasFDerivAt (centeredDifference d τ UT UQ cT cQ)
      (τ • (fderiv ℝ UT (cT+d • y)-fderiv ℝ UQ (cQ+d • y))) y := by
  have hAT : HasFDerivAt (fun z : Plane => cT+d • z) (d • ContinuousLinearMap.id ℝ Plane) y :=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add cT
  have hAQ : HasFDerivAt (fun z : Plane => cQ+d • z) (d • ContinuousLinearMap.id ℝ Plane) y :=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add cQ
  have hh := (((hT.comp y hAT).sub_const (UT cT)).sub
    ((hQ.comp y hAQ).sub_const (UQ cQ))).const_smul (τ/d)
  convert! hh using 1
  ext z
  simp only [smul_apply,sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_sub,smul_smul,
    div_mul_cancel₀ _ hd.ne']

/-- Finite-segment FTC with genuine derivative integrability, not an incoming
integral or nonlinear-remainder certificate. -/
private theorem segment_comparison (H : Plane → Plane) (G : Plane → Plane →L[ℝ] Plane)
    (Q : Plane →L[ℝ] Plane) (M : ℝ) (h0 : H 0=0)
    (hJ : ∀ z ∈ Metric.closedBall (0:Plane) 2, HasFDerivAt H (G z) z)
    (hB : ∀ z ∈ Metric.closedBall (0:Plane) 2, ‖G z-Q‖ ≤ M) :
    ∀ y ∈ Metric.closedBall (0:Plane) 2,
      IntervalIntegrable (fun a : ℝ => G (a • y) y) volume 0 1 ∧
      H y=(∫ a : ℝ in 0..1, G (a • y) y) ∧ ‖H y-Q y‖ ≤ M*‖y‖ := by
  intro y hy
  have hZero : (0:Plane) ∈ Metric.closedBall (0:Plane) 2 := by simp
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB 0 hZero)
  have hSeg (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : a • y ∈ Metric.closedBall (0:Plane) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.1]
    have hy' : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg y)).trans (by simpa only [one_mul] using hy')
  let f := fun a : ℝ => H (a • y)
  have hD (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : HasDerivAt f (G (a • y) y) a :=
    (hJ _ (hSeg a ha)).comp_hasDerivAt a (by simpa only [id_eq,one_smul] using ((hasDerivAt_id a).smul_const y))
  have hGN (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) : ‖G z‖ ≤ ‖Q‖+M := by
    have hh := norm_add_le (G z-Q) Q
    rw [sub_add_cancel] at hh
    exact (hh.trans (add_le_add (hB z hz) le_rfl)).trans_eq (add_comm _ _)
  have hCI : IntegrableOn (fun _ : ℝ => (‖Q‖+M)*‖y‖) (Icc (0:ℝ) 1) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hDI : IntegrableOn (deriv f) (Icc (0:ℝ) 1) volume := hCI.mono'
    (aestronglyMeasurable_deriv f _) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      rw [(hD a ha).deriv]
      exact ((G (a • y)).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hGN _ (hSeg a ha)) (norm_nonneg y)))
  have hGI : IntegrableOn (fun a : ℝ => G (a • y) y) (Icc (0:ℝ) 1) volume := hDI.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact (hD a ha).deriv)
  have hInt := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)).mpr hGI
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a ha => hD a (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ha)) hInt
  have hR (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) :
      HasFDerivAt (fun z => H z-Q z) (G z-Q) z := (hJ z hz).sub Q.hasFDerivAt
  have hNorm := (convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hR z hz).hasFDerivWithinAt) hB hZero hy
  refine ⟨hInt,?_,?_⟩
  · simpa only [f,one_smul,zero_smul,h0,sub_zero] using hFTC.symm
  · simpa only [h0,map_zero,sub_zero,dist_zero_right] using hNorm


/-- The unchanged nearby bound, calibrated to the radius-two chart ball. -/
def comparisonError (q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  let r := timeRatio q L k
  let s := r*v
  UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀*
    (1+te/tau q L k+s)^6*UpperGradientMaterialMeans.errorSize q L E s k+
    12288*(2/D q L k)*(C₀*r+4*s)

/-- Actual nonlinear centered fields, their true signed segment integral,
and the expanding component of the genuine chart projection. -/
def CenteredData (Cproj q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ v : ℝ) : Prop :=
  let dR := d q L k
  let τR := tau q L k
  let t := time te (tau q L (k+1)) v
  let r := timeRatio q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let cT := SourceRigidResidual.mean (fun i => center (μ k i t))
  let cD := SourceRigidResidual.mean (fun i => center (μ (k+1) i t))
  let cQ := SourceRigidResidual.mean (fun i => center (μQ k i t))
  let UT := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t
  let H := centeredDifference dR τR UT UQ cT cQ
  let G := fun y => τR • (fderiv ℝ UT (cT+dR • y)-fderiv ℝ UQ (cQ+dR • y))
  let X := dR⁻¹ • (cT-cD)
  let Q := thirdContraction X (γ^2 • ReceiverCoefficient.actualMoment u r θ (r*v))
  let B := comparisonError q L E K Cp Cg Cgeometry CI CB C₀ te k v
  X ≠ 0 ∧ H 0=0 ∧
    (∀ y ∈ Metric.closedBall (0:Plane) 2, HasFDerivAt H (G y) y ∧
      ‖G y-Q‖/epsilon q L k ≤ B) ∧
    (∀ y ∈ Metric.closedBall (0:Plane) 2,
      IntervalIntegrable (fun a : ℝ => G (a • y) y) volume 0 1 ∧
      H y=(∫ a : ℝ in 0..1, G (a • y) y) ∧
      ∃ R : Plane, H y=Q y+R ∧ ‖R‖/epsilon q L k ≤ B*‖y‖) ∧
    ∀ p : FullChartSmooth.Parameters, p.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1/16 →
      |(SourceShapeProjection.projected p H).2.1-
        (SourceShapeProjection.projected p (fun y => Q y)).2.1|/epsilon q L k ≤ Cproj*B

/-- One chart constant precedes all hierarchy and original-history data. -/
theorem exists_constant : ∃ Cproj : ℝ, 0<Cproj ∧ ∀ {q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (_hk : k+1 ≤ N) (_hT : 0 < T) (_hT1 : T ≤ 1)
    (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L) (_hScale : Real.log 2 ≤ 3*alpha q*L)
    (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64) (_hSmall : 136*h L^beta q < δ)
    (_hta : 0 ≤ ta) (_hsout : 0 ≤ sout) (_hS : 0 < S)
    (_hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (_hK : 0 ≤ K) (_hCp : 0 ≤ Cp) (_hCg : 0 ≤ Cg) (_hE : (eta q L (k+1))^2 ≤ E) (_hE1 : E ≤ 1)
    (_hCI : 0 ≤ CI) (_hCB : 0 ≤ CB) (_hMargin : 2*d q L k ≤ δ*R L k)
    (p : Parameters q L B N) (u : ℝ → VortexState) (_ha : a < 0)
    (_hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (_he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ θ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) ,
    let n := k+1
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let τD := tau q L n
    let te := time ta τD sout
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μ u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0) →
    ∀ v ∈ Icc (0:ℝ) S,
      (∀ XT ∈ Metric.closedBall (SourceRigidResidual.mean (fun i => center (μ k i (time te τD v)))) (2*d q L k),
        DeepEstimate q L CI CB (time te τD v) N k μ XT) →
      QuietEstimate q L (time te τD v) N k μQ →
      CenteredData Cproj q L E K Cp Cg Cgeometry CI CB C₀ te N k μ μQ u θ v := by
  obtain ⟨Cproj,hCproj,hProj⟩ := SourceShapeProjection.exists_bound
  refine ⟨Cproj,hCproj,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB N k hq₀
    hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hE1 hCI hCB hMargin
    p u ha hSource e he ψ θ μQ
  dsimp only
  intro hStage hMacro v hv hDeep hQuiet
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let te := time ta (tau q L (k+1)) sout
  let t := time te (tau q L (k+1)) v
  let dR := d q L k
  let τR := tau q L k
  let cT := SourceRigidResidual.mean (fun i => center (μ k i t))
  let cD := SourceRigidResidual.mean (fun i => center (μ (k+1) i t))
  let cQ := SourceRigidResidual.mean (fun i => center (μQ k i t))
  let UT := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t
  let H := centeredDifference dR τR UT UQ cT cQ
  let G := fun y => τR • (fderiv ℝ UT (cT+dR • y)-fderiv ℝ UQ (cQ+dR • y))
  let X := dR⁻¹ • (cT-cD)
  let r := timeRatio q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let Q := thirdContraction X (γ^2 • ReceiverCoefficient.actualMoment u r θ (r*v))
  let Bnd := comparisonError q L E K Cp Cg Cgeometry CI CB C₀ te k v
  let ε := epsilon q L k
  have hdR := d_pos q L k
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hPoint (c y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) :
      c+dR • y ∈ Metric.closedBall c (2*dR) := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hdR.le]
    have hy' : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_left hy' hdR.le).trans_eq (mul_comm _ _)
  have hAt (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) :=
    on_nearby_stage hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
      hK hCp hCg hE hE1 hCI hCB (by norm_num : (0:ℝ)≤2) hMargin p u ha hSource he ψ θ μQ
      hStage hMacro v hv (cT+dR • y) (hPoint cT y hy) (cQ+dR • y) (hPoint cQ y hy)
      (hDeep _ (hPoint cT y hy)) hQuiet
  have hH0 : H 0=0 := by simp only [H,centeredDifference,smul_zero,add_zero,sub_self]
  have hJ (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : HasFDerivAt H (G y) y :=
    centered_derivative hdR UT UQ cT cQ y (hAt y hy).2.1 (hAt y hy).2.2.1
  have hB (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : ‖G y-Q‖/ε ≤ Bnd := by
    obtain ⟨rem,heq,hnorm⟩ := (hAt y hy).2.2.2
    change G y=Q+rem at heq
    rw [heq,add_sub_cancel_left]
    exact hnorm
  have hBN (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : ‖G y-Q‖ ≤ ε*Bnd :=
    (div_le_iff₀ hε).mp (hB y hy) |>.trans_eq (mul_comm _ _)
  have hSeg := segment_comparison H G Q (ε*Bnd) hH0 hJ hBN
  have hB0 : 0 ≤ ε*Bnd := (norm_nonneg _).trans (hBN 0 (by simp))
  dsimp only [CenteredData]
  refine ⟨(hAt 0 (by simp)).1,hH0,fun y hy => ⟨hJ y hy,hB y hy⟩,?_,?_⟩
  · intro y hy
    have hh := hSeg y hy
    refine ⟨hh.1,hh.2.1,H y-Q y,?_,?_⟩
    · rw [add_comm (Q y),sub_add_cancel]
    · exact (div_le_iff₀ hε).mpr (hh.2.2.trans_eq (by ring))
  · intro p hp hξ
    have hR (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) :
        HasFDerivAt (H-(fun y => Q y)) (G y-Q) y := (hJ y hy).sub Q.hasFDerivAt
    have hGN (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : ‖G y‖ ≤ ‖Q‖+ε*Bnd := by
      have hh := norm_add_le (G y-Q) Q
      rw [sub_add_cancel] at hh
      exact (hh.trans (add_le_add (hBN y hy) le_rfl)).trans_eq (add_comm _ _)
    have hShape := hProj p p H (fun y => Q y) (‖Q‖+ε*Bnd) (ε*Bnd) hp hp hξ hξ
      (fun y hy => (hJ y hy).differentiableAt) (fun y hy => by rw [(hJ y hy).fderiv];exact hGN y hy)
      (fun y hy => (hR y hy).differentiableAt) (fun y hy => by rw [(hR y hy).fderiv];exact hBN y hy)
    simp only [sub_self,norm_zero,mul_zero,zero_add] at hShape
    have hRow := (norm_fst_le (SourceShapeProjection.projected p H-SourceShapeProjection.projected p (fun y => Q y)).2).trans
      (norm_snd_le (SourceShapeProjection.projected p H-SourceShapeProjection.projected p (fun y => Q y)))
    apply (div_le_iff₀ hε).mpr
    exact (hRow.trans hShape).trans_eq (by ring)

end EulerLean.Patch.NonlinearCenteredUpperComparison
