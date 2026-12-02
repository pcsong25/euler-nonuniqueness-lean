import EulerLean.Patch.TriggeredHierarchyInitialCarrier
import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1

/-!
# Actual initial grouped cost at every triggered index

Printed43--44,69. Genuine disk first/square integrals precede all actual
centers. The arbitrary top uses Cv=max(2,norm(centralState(v))); only lower
indices use source-box size2. Both neutral products and ALL variances are
retained. This is physical-zero data, without a future cost/geometry law.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialGroupedCostC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic ConfigurationField
open QuietHierarchyEulerParameterFamily (Parameters radii)
open scoped ENNReal Topology

theorem at_zero {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (hb : ∀ k : ℕ, B * Scales.ReferenceBox.width q L k < 1/16)
    (ψ : ℝ) (n : Fin (N+1)) :
    let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
    let d := Scales.d q L n
    let Cv := max 2 ‖centralState v.1 v.2‖
    let b := fun i => center (μ i)
    let c := SourceRigidResidual.mean b
    (∀ i, Integrable (fun x : Plane => μ i x • x) volume ∧
      Integrable (fun x : Plane => μ i x * ‖x-b i‖^2) volume ∧
      b i = TriggeredHierarchyInitialData.centers q L B p v ψ (n,i) ∧
      variance (μ i) = (Scales.a q L n)^2/2) ∧
    c = (Scales.R L n : Plane) ∧
    (∀ i, ‖b i-c‖ ≤ Cv*d) ∧
    (∀ i j : Fin 4, ‖b i-b j‖ ≤ 2*Cv*d) ∧
    (‖GeneralPairs.m₁ b-c‖ ≤ Cv*d ∧ ‖GeneralPairs.m₂ b-c‖ ≤ Cv*d) ∧
    (∑ i : Fin 4, variance (μ i)) = 2*(Scales.a q L n)^2 ∧
    ‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖) +
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖) +
      (∑ i : Fin 4, variance (μ i)) ≤ 12*Cv^2*d^2+2*(Scales.a q L n)^2 := by
  dsimp only
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
  let d := Scales.d q L n
  let Cv := max 2 ‖centralState v.1 v.2‖
  let b := fun i => center (μ i)
  let c := SourceRigidResidual.mean b
  have hd : 0 < d := Scales.d_pos q L n
  have hCv : 0 ≤ Cv := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  have hnN : (n:ℕ) ≤ N := Nat.le_of_lt_succ n.isLt
  have hFirst := (TriggeredHierarchyFiniteTagDataC1.initial_impulse p v he ψ n hnN).1
  have hDisk (i : Fin 4) : μ i = InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (TriggeredHierarchyInitialData.centers q L B p v ψ (n,i)) := by
    have hh := ((he ψ).2.2.2.2 (n,i)).2.1
    funext x
    simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hnN,
      TriggeredHierarchyInitialData.initialTag,radii,TranslatedDiskLp.density,
      InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using congrFun hh x
  have hCenter (i : Fin 4) : b i = TriggeredHierarchyInitialData.centers q L B p v ψ (n,i) := by
    change center (μ i) = _
    rw [hDisk i]
    exact InitialClusterEnergy.center_translatedDensity (Scales.a_pos q L n) _
  have hSquare (i : Fin 4) : Integrable (fun x : Plane => μ i x * ‖x-b i‖^2) volume ∧
      variance (μ i) = (Scales.a q L n)^2/2 := by
    change Integrable (fun x : Plane => μ i x * ‖x-center (μ i)‖^2) volume ∧ _
    rw [hDisk i]
    exact InitialClusterEnergy.variance_translatedDensity (Scales.a_pos q L n) _
  have hMean : c = (Scales.R L n : Plane) := by
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    simp only [hCenter]
    by_cases hn : (n:ℕ) = N
    · simp [TriggeredHierarchyInitialData.centers,hn,
        centralState_zero,centralState_one,centralState_two,centralState_three,map_neg,smul_neg]
      ring
    · simp [TriggeredHierarchyInitialData.centers,hn,
        QuietHierarchyEulerParameterFamily.centers,CenteredGeometry.configuration,CenteredGeometry.points]
      ring
  have hSize (i : Fin 4) : ‖b i-c‖ ≤ Cv*d := by
    rw [hMean,hCenter]
    by_cases hn : (n:ℕ) = N
    · simp [TriggeredHierarchyInitialData.centers,hn,
        Real.norm_of_nonneg (Scales.d_pos q L N).le]
      have hh := mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (centralState v.1 v.2) i).trans (le_max_right 2 _))
        (Scales.d_pos q L N).le
      simpa only [Cv,d,hn,mul_comm] using hh
    · have hp : |p.val n| ≤ 1/16 := (p.property n).trans (hb n).le
      have hh := (CenteredGeometry.source_box_geometry 1 (p.val n) 0 0 0
        (by norm_num) hp (by norm_num) (by norm_num)).2.1 i
      change ‖TriggeredHierarchyInitialData.centers q L B p v ψ (n,i)-(Scales.R L n:Plane)‖ ≤
        Cv*Scales.d q L n
      simp only [TriggeredHierarchyInitialData.centers,if_neg hn,
        QuietHierarchyEulerParameterFamily.centers,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (Scales.d_pos q L n).le]
      exact (mul_le_mul_of_nonneg_left (hh.trans (le_max_left 2 ‖centralState v.1 v.2‖))
        (Scales.d_pos q L n).le).trans_eq (mul_comm _ _)
  have hDiam (i j : Fin 4) : ‖b i-b j‖ ≤ 2*Cv*d := by
    have hh := (norm_sub_le (b i-c) (b j-c)).trans (add_le_add (hSize i) (hSize j))
    simpa only [sub_sub_sub_cancel_right] using hh.trans_eq (by ring)
  have hMid (i j : Fin 4) : ‖(b i+b j)/2-c‖ ≤ Cv*d := by
    have hEq : (b i+b j)/2-c = ((b i-c)+(b j-c))/2 := by ring
    rw [hEq,norm_div]
    norm_num only [Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (((norm_add_le _ _).trans (add_le_add (hSize i) (hSize j))).trans_eq (by ring))
  have hSum : (∑ i : Fin 4, variance (μ i)) = 2*(Scales.a q L n)^2 := by
    simp only [(fun i => (hSquare i).2),Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    ring
  have hProduct (i j : Fin 4) : ‖b i-b j‖*(‖(b i+b j)/2-c‖+‖b i-b j‖) ≤ 6*Cv^2*d^2 :=
    (mul_le_mul (hDiam i j) (add_le_add (hMid i j) (hDiam i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  refine ⟨fun i => ⟨hFirst i,(hSquare i).1,hCenter i,(hSquare i).2⟩,
    hMean,hSize,hDiam,⟨hMid 0 2,hMid 1 3⟩,hSum,?_⟩
  exact (add_le_add (add_le_add (hProduct 0 2) (hProduct 1 3)) hSum.le).trans_eq (by ring)

end EulerLean.Patch.TriggeredHierarchyInitialGroupedCostC1
