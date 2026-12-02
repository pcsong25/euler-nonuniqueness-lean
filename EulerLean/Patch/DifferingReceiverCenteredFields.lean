import EulerLean.Patch.NonlinearCenteredUpperComparison

/-! Printed53: change the actual receiver configuration as well as the
mean-centered field. Literal real chart phases remain part of the distance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.DifferingReceiverCenteredFields
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 PhysicalNeutralGradientTails
open HierarchyQuietSelectedNeutralUpperC1 NonlinearCenteredUpperComparison
open MatchedOutgoingPhysicalGradient NearbyReceiverMaterialQuadrupole
open TriggeredOutgoingFullAgeImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open KernelGradient RemoteGradient
open scoped ENNReal

/-- Actual one-history mean-centered field; time is already physical. -/
def centeredField (q L t : ℝ) (N k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (y : Plane) : Plane :=
  let dR := d q L k
  let τR := tau q L k
  let U := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let c := SourceRigidResidual.mean (fun i => center (μ k i t))
  (τR/dR) • (U (c+dR • y)-U c)

def quietBudget (q L t : ℝ) (k : ℕ) : ℝ :=
  let r := tau q L (k+1)/tau q L k
  let age := t/tau q L k
  32*impulseConstant*(positionRatio q L k)^2*(r*age+age^2)+192*costConstant*r

private theorem quiet_spatial {q L t : ℝ} {N k : ℕ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hQ : QuietEstimate q L t N k μ) :
    ∀ y ∈ Metric.closedBall (0:Plane) 2,
      HasFDerivAt (centeredField q L t N k μ)
        (tau q L k • fderiv ℝ (HierarchyNormalizedRemoteSplit.upper q L N k strength μ t)
          (SourceRigidResidual.mean (fun i => center (μ k i t))+d q L k • y)) y ∧
      ‖fderiv ℝ (centeredField q L t N k μ) y‖/epsilon q L k ≤ quietBudget q L t k := by
  intro y hy
  let dR := d q L k
  let τR := tau q L k
  let U := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let c := SourceRigidResidual.mean (fun i => center (μ k i t))
  have hd := d_pos q L k
  have hτ := tau_pos q L k
  have hPoint : c+dR • y ∈ Metric.closedBall c (2*dR) := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    have hn : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    exact (mul_le_mul_of_nonneg_left hn hd.le).trans_eq (mul_comm _ _)
  have hRows := hQ (c+dR • y) hPoint
  have hAffine : HasFDerivAt (fun z : Plane => c+dR • z) (dR • ContinuousLinearMap.id ℝ Plane) y :=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul dR).const_add c
  have hdR : 0 < dR := hd
  have hJet : HasFDerivAt (centeredField q L t N k μ) (τR • fderiv ℝ U (c+dR • y)) y := by
    have hh := (((hRows.2.1.comp y hAffine).sub_const (U c)).const_smul (τR/dR))
    convert! hh using 1
    ext z
    simp only [U,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,div_mul_cancel₀ _ hdR.ne']
  refine ⟨hJet,?_⟩
  rw [hJet.fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
  simpa only [U,quietBudget,mul_assoc] using hRows.2.2.2.1

/-- The actual quiet field pays both chart-Jacobian and evaluation changes;
no desired projection difference or common phase is supplied. -/
private theorem exists_quiet_projection : ∃ C : ℝ, 0<C ∧ ∀ {q L t : ℝ} {N k : ℕ},
    0<L → ∀ {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}, QuietEstimate q L t N k μ →
    ∀ pT pQ : FullChartSmooth.Parameters, pT.1 ∈ smallSaddleBox → pQ.1 ∈ smallSaddleBox →
      ‖pT.2.2‖ ≤ 1/16 → ‖pQ.2.2‖ ≤ 1/16 →
      |(SourceShapeProjection.projected pT (centeredField q L t N k μ)).2.1-
        (SourceShapeProjection.projected pQ (centeredField q L t N k μ)).2.1|/epsilon q L k ≤
          C*quietBudget q L t k*‖pT-pQ‖ := by
  obtain ⟨C,hC,hBound⟩ := SourceShapeProjection.exists_bound
  refine ⟨C,hC,?_⟩
  intro q L t N k hL μ hQuiet pT pQ hpT hpQ hξT hξQ
  let H := centeredField q L t N k μ
  have hε := epsilon_pos hL q k
  have hJ (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) := quiet_spatial hQuiet y hy
  have hGN (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : ‖fderiv ℝ H y‖ ≤ epsilon q L k*quietBudget q L t k :=
    ((div_le_iff₀ hε).mp (hJ y hy).2).trans_eq (mul_comm _ _)
  have hSame : H-H=(fun _ : Plane => 0) := by funext y;exact sub_self _
  have hh := hBound pT pQ H H (epsilon q L k*quietBudget q L t k) 0 hpT hpQ hξT hξQ
    (fun y hy => (hJ y hy).1.differentiableAt) hGN
    (fun y _ => by rw [hSame];exact differentiableAt_const 0)
    (fun y _ => by simp)
  have hRow := (norm_fst_le (SourceShapeProjection.projected pT H-SourceShapeProjection.projected pQ H).2).trans
    (norm_snd_le (SourceShapeProjection.projected pT H-SourceShapeProjection.projected pQ H))
  apply (div_le_iff₀ hε).mpr
  exact (hRow.trans hh).trans_eq (by ring)

/-- Retain the whole actual common-path packet before comparing the two
queried receiver configurations, including their original real phases. -/
def DifferentData (Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ v : ℝ) : Prop :=
  let t := time te (tau q L (k+1)) v
  let r := timeRatio q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let cT := SourceRigidResidual.mean (fun i => center (μ k i t))
  let cD := SourceRigidResidual.mean (fun i => center (μ (k+1) i t))
  let Q := thirdContraction ((d q L k)⁻¹ • (cT-cD))
    (γ^2 • ReceiverCoefficient.actualMoment u r θ (r*v))
  let B := comparisonError q L E K Cp Cg Cgeometry CI CB C₀ te k v
  CenteredData Cproj q L E K Cp Cg Cgeometry CI CB C₀ te N k μ μQ u θ v ∧
    ∀ pT pQ : FullChartSmooth.Parameters, pT.1 ∈ smallSaddleBox → pQ.1 ∈ smallSaddleBox →
      ‖pT.2.2‖ ≤ 1/16 → ‖pQ.2.2‖ ≤ 1/16 →
      |(SourceShapeProjection.projected pT (centeredField q L t N k μ)).2.1-
        (SourceShapeProjection.projected pQ (centeredField q L t N k μQ)).2.1-
        (SourceShapeProjection.projected pT (fun y => Q y)).2.1|/epsilon q L k ≤
          C*(B+quietBudget q L t k*‖pT-pQ‖)

/-- Both constants precede every scale, cutoff, history, time and queried chart. -/
theorem exists_constants : ∃ Cproj C : ℝ, 0<Cproj ∧ 0<C ∧ ∀ {q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB : ℝ}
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
      DifferentData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te N k μ μQ u θ v := by
  obtain ⟨Cproj,hCproj,hParent⟩ := NonlinearCenteredUpperComparison.exists_constant
  obtain ⟨Cq,hCq,hQuietProjection⟩ := exists_quiet_projection
  refine ⟨Cproj,Cproj+Cq,hCproj,add_pos hCproj hCq,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry rn ap Rp Cp Cg K E a C₀ CI CB N k hq₀
    hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hE1 hCI hCB hMargin
    p u ha hSource e he ψ θ μQ
  dsimp only
  intro hStage hMacro v hv hDeep hQuiet
  have hOld := hParent hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
    hK hCp hCg hE hE1 hCI hCB hMargin p u ha hSource he ψ θ μQ hStage hMacro v hv hDeep hQuiet
  refine ⟨hOld,?_⟩
  intro pT pQ hpT hpQ hξT hξQ
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let te := time ta (tau q L (k+1)) sout
  let t := time te (tau q L (k+1)) v
  let HT := centeredField q L t N k μ
  let HQ := centeredField q L t N k μQ
  let Bnd := comparisonError q L E K Cp Cg Cgeometry CI CB C₀ te k v
  let Q := thirdContraction ((d q L k)⁻¹ •
      (SourceRigidResidual.mean (fun i => center (μ k i t))-
        SourceRigidResidual.mean (fun i => center (μ (k+1) i t))))
    ((Gamma q L (k+1)/Gamma q L k)^2 • ReceiverCoefficient.actualMoment u (timeRatio q L k) θ (timeRatio q L k*v))
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hSplit : centeredDifference (d q L k) (tau q L k)
      (HierarchyNormalizedRemoteSplit.upper q L N k strength μ t)
      (HierarchyNormalizedRemoteSplit.upper q L N k strength μQ t)
      (SourceRigidResidual.mean (fun i => center (μ k i t)))
      (SourceRigidResidual.mean (fun i => center (μQ k i t))) = HT-HQ := by
    funext y
    exact smul_sub _ _ _
  have hCommon := hOld.2.2.2.2 pT hpT hξT
  rw [hSplit] at hCommon
  change |(SourceShapeProjection.projected pT (HT-HQ)).2.1-
    (SourceShapeProjection.projected pT (fun y => Q y)).2.1|/epsilon q L k ≤ Cproj*Bnd at hCommon
  have hChange := hQuietProjection (L_pos_of_log_eight_le hL) hQuiet pT pQ hpT hpQ hξT hξQ
  have hB : 0 ≤ Bnd := by
    have hh := (hOld.2.2.1 0 (by simp)).2
    exact (div_nonneg (norm_nonneg _) hε.le).trans hh
  have hBQ : 0 ≤ quietBudget q L t k := by
    have hh := (quiet_spatial hQuiet 0 (by simp)).2
    exact (div_nonneg (norm_nonneg _) hε.le).trans hh
  rw [SourceShapeProjection.projected_sub] at hCommon
  have hTriangle : |(SourceShapeProjection.projected pT HT).2.1-
      (SourceShapeProjection.projected pQ HQ).2.1-
      (SourceShapeProjection.projected pT (fun y => Q y)).2.1| ≤
    |(SourceShapeProjection.projected pT HT).2.1-(SourceShapeProjection.projected pT HQ).2.1-
      (SourceShapeProjection.projected pT (fun y => Q y)).2.1|+
    |(SourceShapeProjection.projected pT HQ).2.1-(SourceShapeProjection.projected pQ HQ).2.1| := by
    have he : (SourceShapeProjection.projected pT HT).2.1-
        (SourceShapeProjection.projected pQ HQ).2.1-
        (SourceShapeProjection.projected pT (fun y => Q y)).2.1 =
      ((SourceShapeProjection.projected pT HT).2.1-(SourceShapeProjection.projected pT HQ).2.1-
        (SourceShapeProjection.projected pT (fun y => Q y)).2.1)+
      ((SourceShapeProjection.projected pT HQ).2.1-(SourceShapeProjection.projected pQ HQ).2.1) := by ring
    rw [he]
    exact abs_add_le _ _
  calc
    _ ≤ (|(SourceShapeProjection.projected pT HT).2.1-(SourceShapeProjection.projected pT HQ).2.1-
        (SourceShapeProjection.projected pT (fun y => Q y)).2.1|+
      |(SourceShapeProjection.projected pT HQ).2.1-(SourceShapeProjection.projected pQ HQ).2.1|)/epsilon q L k :=
        div_le_div_of_nonneg_right hTriangle hε.le
    _ ≤ Cproj*Bnd+Cq*quietBudget q L t k*‖pT-pQ‖ := by
      rw [add_div]
      exact add_le_add hCommon hChange
    _ ≤ (Cproj+Cq)*(Bnd+quietBudget q L t k*‖pT-pQ‖) := by
      nlinarith [mul_nonneg hCq.le hB,mul_nonneg hCproj.le (mul_nonneg hBQ (norm_nonneg (pT-pQ)))]

end EulerLean.Patch.DifferingReceiverCenteredFields
