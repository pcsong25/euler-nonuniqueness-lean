import EulerLean.Foundation.InteriorRightSlopeIntegral
import EulerLean.Patch.PresectionEntryDiscrepancy
import EulerLean.Scales.PresectionComparisonClock

/-! Printed p. 55. Integrate the three original comparison rows before
the adjacent outgoing section and keep the inherited expanding component
at the start of the receiver's clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionEntryEstimate
open Set Filter MeasureTheory Euler Vortex Scales FullChartSmooth
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open PresectionComparisonClock WeightedWienerSpace
open scoped Topology

/-- On a short prefix, integrate actual vector jets of the fine chart
and scaled offset together with an interior right-slope bound for the
finite coarse maximum. All three row prices and the entry value use
the same physical paths. -/
theorem integral {q L κ Λ S C : ℝ} (hS : 0 ≤ S) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    let τ := tau q L n
    let p := fun h s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*s)
    let X := fun s => (positionRatio q L n)⁻¹ • ((p 1 s).2.2-(p 0 s).2.2)
    let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (τ*s)
    let W := fun s => PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*s)
    let F := fun s => C*W s+C*(epsilon q L n*source q L n s+(eta q L n)^2)
    ContinuousOn W (Icc 0 S) → W 0=0 →
    (∀ s ∈ Ioo (0:ℝ) S, ∃ (v : FullChartSmooth.Parameters) (w : Plane) (c : ℝ),
      HasDerivAt (fun z => p 1 z-p 0 z) v s ∧ HasDerivAt X w s ∧
      (∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, (E (s+h)-E s)/h ≤ c+ε) ∧ ‖v‖+‖w‖+c ≤ F s) →
    ∀ u ∈ Icc (0:ℝ) S, W u ≤ ∫ s in 0..u, F s := by
  dsimp only
  let τ := tau q L n
  let p := fun h s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*s)
  let X := fun s => (positionRatio q L n)⁻¹ • ((p 1 s).2.2-(p 0 s).2.2)
  let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (τ*s)
  let W := fun s => PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*s)
  let F := fun s => C*W s+C*(epsilon q L n*source q L n s+(eta q L n)^2)
  intro hW hZ hRows
  have hF : ContinuousOn F (Icc 0 S) := by
    have hsrc : Continuous (source q L n) := by unfold source; fun_prop
    exact (hW.const_mul C).add (((hsrc.const_mul _).add continuous_const).const_mul C).continuousOn
  have hWS (s : ℝ) : W s=‖p 1 s-p 0 s‖+‖X s‖+E s := rfl
  have hSl (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, (W (s+h)-W s)/h ≤ F s+ε := by
    obtain ⟨v,w,c,hv,hw,hE,hSum⟩ := hRows s hs
    have hε : 0 < ε/3 := by linarith
    have h1 := InteriorRightSlopeIntegral.norm_slope hv (le_refl ‖v‖) hε
    have h2 := InteriorRightSlopeIntegral.norm_slope hw (le_refl ‖w‖) hε
    filter_upwards [h1,h2,hE (ε/3) hε] with h hf hx hc
    change (‖p 1 (s+h)-p 0 (s+h)‖-‖p 1 s-p 0 s‖)/h ≤ ‖v‖+ε/3 at hf
    change (‖X (s+h)‖-‖X s‖)/h ≤ ‖w‖+ε/3 at hx
    change (E (s+h)-E s)/h ≤ c+ε/3 at hc
    change ‖v‖+‖w‖+c ≤ F s at hSum
    rw [hWS,hWS]
    calc
      _ = (‖p 1 (s+h)-p 0 (s+h)‖-‖p 1 s-p 0 s‖)/h+(‖X (s+h)‖-‖X s‖)/h+(E (s+h)-E s)/h := by ring
      _ ≤ F s+ε := by linarith only [hf,hx,hc,hSum]
  intro u hu
  have h := InteriorRightSlopeIntegral.bound (W:=W) hS hW hF hSl u hu
  change W 0=0 at hZ
  simpa only [hZ,zero_add] using h

/-- One hierarchy scale works for all receiver labels, cutoffs and
entry times on the finite schedule. The rows are tested only at
interior times and the inherited value is evaluated at the actual
event origin. -/
theorem uniformly_small {q Cs C tol : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ (n N : ℕ) (te κ Λ : ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
      (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let τ := tau q L n
    let S := te/τ
    let p := fun h s => actualParameters q L (μ h) n (Φ (Fin.last n) h) (τ*s)
    let X := fun s => (positionRatio q L n)⁻¹ • ((p 1 s).2.2-(p 0 s).2.2)
    let E := fun s => coordinateMaximum q L κ Λ μ n Φ G (τ*s)
    let W := fun s => PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*s)
    0 ≤ te → te ≤ Cs*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    ContinuousOn W (Icc 0 S) → PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G 0=0 →
    (∀ s ∈ Ioo (0:ℝ) S, ∃ (v : FullChartSmooth.Parameters) (w : Plane) (c : ℝ),
      HasDerivAt (fun z => p 1 z-p 0 z) v s ∧ HasDerivAt X w s ∧
      (∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, (E (s+h)-E s)/h ≤ c+ε) ∧
      ‖v‖+‖w‖+c ≤ C*W s+C*(epsilon q L n*source q L n s+(eta q L n)^2)) →
    (∀ s ∈ Icc (0:ℝ) S, W s/epsilon q L n ≤ C*Real.exp (C*s)*accumulated q L n s) ∧
    1 ≤ Real.exp (C*S) ∧ Real.exp (C*S) < 1+tol ∧
    PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G te ≤ tol*epsilon q L n ∧
    |MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n)) 0| ≤ tol*epsilon q L n := by
  filter_upwards [PresectionComparisonClock.uniformly_small hq hCs hC htol,
    eventually_gt_atTop (0:ℝ)] with L hL hpos
  intro n N te κ Λ μ Φ G
  dsimp only
  let τ := tau q L n
  let S := te/τ
  let W := fun s => PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*s)
  intro ht hSched hW h₀ hRows
  have hτ : 0 < τ := tau_pos q L n
  have hS : 0 ≤ S := div_nonneg ht hτ.le
  have hZ : W 0 = 0 := by simpa only [W,mul_zero] using h₀
  have hI := integral (C:=C) hS n μ Φ G hW hZ hRows
  have hG := subsolution hpos hS hC n W hW hZ hI
  obtain ⟨_,hElo,hEhi,hSmall⟩ := hL n N te ht hSched
  have hPrice := (hG S ⟨hS,le_rfl⟩).trans hSmall
  have hEnd : τ*S = te := mul_div_cancel₀ te hτ.ne'
  have he := (div_le_iff₀ (epsilon_pos hpos q n)).mp hPrice
  change PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*S) ≤ _ at he
  rw [hEnd] at he
  exact ⟨hG,hElo,hEhi,he,(PresectionEntryDiscrepancy.inherited_component q L κ Λ te n μ Φ G).trans he⟩

end EulerLean.Patch.PresectionEntryEstimate
