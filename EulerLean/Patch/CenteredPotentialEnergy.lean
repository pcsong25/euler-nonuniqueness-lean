import EulerLean.Patch.CenteredStreamRate
import EulerLean.Patch.CorrectedEnergyStatic

/-!
# The original corrected energy as actual centered potential tests

Source PDF p.76, equation (7.2). Genuine weighted integrability and the
actual unit mass/centroid remove constant and linear potential terms
BEFORE the finite energy is rearranged. This keeps the literal original
potential and corrected energy; no time jet, energy law or rate is an input.
-/

noncomputable section
namespace EulerLean.Patch.CenteredPotentialEnergy
open Set Filter MeasureTheory Euler AdaptedRadius CorrectedEnergyStatic
open scoped ENNReal

theorem correctedEnergy_eq_centered {ι : Type*} [Fintype ι] [LinearOrder ι]
    (η : ℝ) (ε : ι → ℝ) (μ : ι → Plane → ℝ) (P : Plane → ℝ) {r : ℝ}
    (hTop : ∀i,MemLp (μ i) ⊤ volume) (hmass : ∀i,(∫x:Plane,μ i x)=1)
    (hs : ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ i)) r→μ i x=0)
    (hP : ∀i,ContinuousOn P (Metric.closedBall (center (μ i)) r)) :
    (∀i,Integrable (fun x:Plane=>μ i x*centeredStream P (center (μ i)) (x-center (μ i))) volume) ∧
      correctedEnergy η ε μ P = ClusterEnergy.kineticEnergy ε μ-pointHamiltonian ε μ-
        (∑i,ε i*∫x:Plane,μ i x*centeredStream P (center (μ i)) (x-center (μ i)))-
        (Fintype.card ι:ℝ)/2*LogEnergyIntegrability.selfEnergy (DiskDensity.density η) := by
  have hh (i:ι) := CenteredStreamRate.integral_remainder_eq (hTop i) (hmass i) (hs i) (hP i)
  have hsum : (∑i,ε i*∫x:Plane,μ i x*centeredStream P (center (μ i)) (x-center (μ i)))=
      (∑i,ε i*∫x:Plane,μ i x*P x)-(∑i,ε i*P (center (μ i))) := by
    calc
      _ = ∑i,ε i*((∫x:Plane,μ i x*P x)-P (center (μ i))) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simpa only [centeredStream,CenteredStreamRate.remainder,CenteredStreamRate.center,CorrectedEnergyStatic.center,add_sub_cancel] using (hh i).2
      _ = _ := by simp only [mul_sub,Finset.sum_sub_distrib]
  refine ⟨fun i=>by simpa only [centeredStream,CenteredStreamRate.remainder,CenteredStreamRate.center,CorrectedEnergyStatic.center,add_sub_cancel] using (hh i).1,?_⟩
  rw [hsum]
  unfold correctedEnergy
  ring

end EulerLean.Patch.CenteredPotentialEnergy
