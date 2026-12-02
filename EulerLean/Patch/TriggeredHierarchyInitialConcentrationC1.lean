import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.TranslatedDiskInitialConcentration

/-!
# Actual physical-zero concentration data at EVERY triggered index

Original tag traces identify the literal disks before any moment or
energy calculation. True first, square, logarithmic and twenty-fourth
integrals precede the Cinit=2 entry bounds. Only eta<=1 is needed;
physical a=d*eta need not be<=1. The original disks, centers, phase and
physical time zero are retained, including the arbitrary top state.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialConcentrationC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic InitialClusterEnergy
open QuietHierarchyEulerParameterFamily (Parameters radii)
open scoped ENNReal Topology

theorem at_zero {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (ψ : ℝ) (n : ℕ) (hn : n ≤ N) (hEta : Scales.eta q L n ≤ 1) :
    let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
    let d := Scales.d q L n
    let η := Scales.eta q L n
    let a := Scales.a q L n
    let b := fun i : Fin 4 => TriggeredHierarchyInitialData.centers q L B p v ψ
      (⟨n,Nat.lt_succ_of_le hn⟩,i)
    ∀ i : Fin 4,
      μ i = translatedDensity a (b i) ∧
      Integrable (fun x : Plane => μ i x • x) volume ∧ center (μ i) = b i ∧
      Integrable (fun x : Plane => μ i x * ‖x-center (μ i)‖^2) volume ∧
      variance (μ i) = a^2/2 ∧
      Integrable (LogInteraction.density (μ i) (μ i)) (volume.prod volume) ∧
      deficit a (μ i) = 0 ∧ variance (μ i)+d^2*deficit a (μ i) ≤ 2*a^2 ∧
      Integrable (fun x : Plane => μ i x * ‖x-center (μ i)‖^24) volume ∧
      (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) = a^24/13 ∧
      0 ≤ (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) ∧
      (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) ≤ 2*d^24*η^8 ∧
      (∀ x : Plane, x ∉ Metric.closedBall (center (μ i)) a → μ i x = 0) ∧
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ i))
        (d*(2*SupportScale.polynomialRadius η 0)) → μ i x = 0 := by
  dsimp only
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i 0
  let d := Scales.d q L n
  let η := Scales.eta q L n
  let a := Scales.a q L n
  let b := fun i : Fin 4 => TriggeredHierarchyInitialData.centers q L B p v ψ
    (⟨n,Nat.lt_succ_of_le hn⟩,i)
  have hd : 0 < d := Scales.d_pos q L n
  have hη : 0 < η := Scales.eta_pos q L n
  have ha : 0 < a := Scales.a_pos q L n
  have hDisk (i : Fin 4) : μ i = translatedDensity a (b i) := by
    have hh := ((he ψ).2.2.2.2 (⟨n,Nat.lt_succ_of_le hn⟩,i)).2.1
    funext x
    simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn,
      TriggeredHierarchyInitialData.initialTag,radii,TranslatedDiskLp.density,
      translatedDensity,sub_eq_add_neg] using congrFun hh x
  have hPoly := SupportComparisonBarrier.core_le_polynomialRadius hη hEta (le_rfl : (0 : ℝ) ≤ 0)
  have hRadius : a ≤ d*(2*SupportScale.polynomialRadius η 0) := by
    have hp : η ≤ 2*SupportScale.polynomialRadius η 0 := by linarith only [hPoly,hη]
    simpa only [a,Scales.a] using mul_le_mul_of_nonneg_left hp hd.le
  have hPow : η^24 ≤ η^8 := pow_le_pow_of_le_one hη.le hEta (by norm_num : (8 : ℕ) ≤ 24)
  intro i
  have hFirst : Integrable (fun x : Plane => μ i x • x) volume := by
    rw [hDisk i]
    exact integrable_weighted_translated a (b i) continuous_id
  have hCenter : center (μ i) = b i := by
    rw [hDisk i]
    exact center_translatedDensity ha _
  have hSquare : Integrable (fun x : Plane => μ i x * ‖x-center (μ i)‖^2) volume ∧
      variance (μ i) = a^2/2 := by
    rw [hDisk i]
    exact variance_translatedDensity ha _
  have hLog : Integrable (LogInteraction.density (μ i) (μ i)) (volume.prod volume) := by
    rw [hDisk i]
    exact (selfEnergy_translatedDensity a (b i)).1
  have hDeficit : deficit a (μ i) = 0 := by rw [hDisk i,deficit_translatedDensity]
  have hEntry : variance (μ i)+d^2*deficit a (μ i) ≤ 2*a^2 := by
    rw [hSquare.2,hDeficit,mul_zero,add_zero]
    nlinarith only [sq_nonneg a]
  have hMoment : Integrable (fun x : Plane => μ i x * ‖x-center (μ i)‖^24) volume ∧
      (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) = a^24/13 := by
    rw [hDisk i]
    exact TranslatedDiskInitialConcentration.moment_twenty_four ha _
  have hMomentPos : 0 ≤ (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) := by
    rw [hMoment.2]
    positivity
  have hMomentBound : (∫ x : Plane, μ i x * ‖x-center (μ i)‖^24) ≤ 2*d^24*η^8 := by
    calc
      _ = a^24/13 := hMoment.2
      _ ≤ a^24 := by nlinarith only [pow_nonneg ha.le 24]
      _ = d^24*η^24 := by
        change (d*η)^24 = d^24*η^24
        exact mul_pow d η 24
      _ ≤ d^24*η^8 := mul_le_mul_of_nonneg_left hPow (pow_nonneg hd.le 24)
      _ ≤ 2*d^24*η^8 := by nlinarith only [mul_nonneg (pow_nonneg hd.le 24) (pow_nonneg hη.le 8)]
  have hCore (x : Plane) (hx : x ∉ Metric.closedBall (center (μ i)) a) : μ i x = 0 := by
    rw [hCenter] at hx
    rw [hDisk i]
    exact translatedDensity_zero_of_notMem (fun hin => hx (Metric.ball_subset_closedBall hin))
  refine ⟨hDisk i,hFirst,hCenter,hSquare.1,hSquare.2,hLog,hDeficit,hEntry,
    hMoment.1,hMoment.2,hMomentPos,hMomentBound,hCore,?_⟩
  exact Eventually.of_forall fun x hx => hCore x
    (fun hin => hx (Metric.closedBall_subset_closedBall hRadius hin))

end EulerLean.Patch.TriggeredHierarchyInitialConcentrationC1
