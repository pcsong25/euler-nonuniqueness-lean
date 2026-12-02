import EulerLean.Patch.TriggeredHierarchyInitialNonUPrefixC1
import EulerLean.Patch.SourceChartPhysicalPairGapC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-!
# Actual lower patch gaps on a genuine triggered initial prefix

Printed28,69. The SAME original history's actual initial non-U producer
supplies genuine cores and chart witnesses internally. Current Top and
the actual Haar first moments precede physical gaps. All ordered labels
and closed endpoints are retained. No top quiet chart or future gap is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyLowerPatchGapPrefixC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B r C : ℝ} {N : ℕ} {hq : 1 < q}
    (hr : 0 < r) (hrmax : r ≤ 1/64) (hC : 1 ≤ C)
    (hb : ∀ k : ℕ, B*Scales.ReferenceBox.width q L k < 1/16)
    (hEta : ∀ n : Fin (N+1), (n:ℕ) < N → Scales.eta q L n < r)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    ∃ S : ℝ, 0 < S ∧ S ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) S,
      ∀ n : Fin (N+1), (n:ℕ) < N →
      let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t
      let d := Scales.d q L n
      (∀ i, Integrable (fun x : Plane => μ i x • x) volume ∧
        Integrable (fun y : Plane => CanonicalSpatialRescaling.density d 1 (μ i) y • y) volume ∧
        center (CanonicalSpatialRescaling.density d 1 (μ i)) = d⁻¹ • center (μ i)) ∧
      (∀ i j : Fin 4, i ≠ j → d/2 ≤ ‖center (μ i)-center (μ j)‖) ∧
      ∀ i : Fin 4, ∀ᵐ x ∂(volume:Measure Plane), μ i x ≠ 0 →
        ∀ j ∈ Finset.univ.erase i, ∀ᵐ y ∂(volume:Measure Plane), μ j y ≠ 0 →
          (1/4:ℝ)*d ≤ ‖x-y‖ := by
  obtain ⟨S,hS,hS1,hLower⟩ := TriggeredHierarchyInitialNonUPrefixC1.exists_prefix hr hC hb hEta p v he ψ
  obtain ⟨hFlow,_,_,_,_,hTags,hInitial,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  refine ⟨S,hS,hS1,?_⟩
  intro t ht n hn
  dsimp only
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t
  let d := Scales.d q L n
  have hd : 0 < d := Scales.d_pos q L n
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hS1⟩
  have hnN : (n:ℕ) ≤ N := Nat.le_of_lt_succ n.isLt
  have hTop (i : Fin 4) : MemLp (μ i) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTags n i)
      (hInitial n hnN i).2.1 t ht1).1
  have hOriginal := hLower t ht n hn
  obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hChart⟩ := hOriginal.2.2.2.1
  have hCore (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (μ i)) (d*r) → μ i x = 0 := by
    have hh := hOriginal.2.2.2.2 i
    filter_upwards [hh] with x hx hout
    exact hx (fun hin => hout (by simpa only [mul_comm] using Metric.ball_subset_closedBall hin))
  have hMom (i : Fin 4) := SourceCenteredCarrierScalingC1.properties (r:=r) hd (hTop i) (hCore i)
  have hCoreN (i : Fin 4) : ∀ᵐ y ∂(volume:Measure Plane),
      y ∉ Metric.ball (center (CanonicalSpatialRescaling.density d 1 (μ i))) (2*r) →
      CanonicalSpatialRescaling.density d 1 (μ i) y = 0 := by
    have hh := (hMom i).2.2.2.mp (hCore i)
    filter_upwards [hh] with y hy hout
    exact hy (fun hin => hout (Metric.closedBall_subset_ball (by linarith only [hr] : r < 2*r) hin))
  have hGaps := SourceChartPhysicalPairGapC1.properties hd μ hTop (fun i => center (μ i))
    (fun _ => d*r) hCore hA.le hU.le hV.le hξ.le hChart hCoreN
  have hQuarter : (1/4:ℝ)*d ≤ (1/2-2*(2*r))*d := by
    nlinarith only [hrmax,hd]
  refine ⟨hGaps.1,hGaps.2.1,?_⟩
  intro i
  exact (hGaps.2.2.2 i).mono (fun x hx hActive j hj =>
    (hx hActive j hj).mono (fun y hy hOther => hQuarter.trans (hy hOther)))

end EulerLean.Patch.TriggeredHierarchyLowerPatchGapPrefixC1
