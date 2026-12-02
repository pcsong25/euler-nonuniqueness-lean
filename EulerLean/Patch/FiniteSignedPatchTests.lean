import EulerLean.Patch.LocalizedSignedPatchTest
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# ONE fixed signed smooth patch test on an infinite strict subsequence

Source PDF74. Primary compactness constructs one finite delta/32 net of
the fixed closed quarter-ball around e1. For each of its nodes and each
of the four ORIGINAL physical signs, take the actual smooth positive
bump from LocalizedSignedPatchTest times that sign. The entire finite
family depends only on delta and the fixed signs, before ALL cutoffs.

At each cutoff actual patch mass/support/isolation data give a member
with a genuine integrable signed pairing at least Gamma; no absolute
value replaces that lower bound. The PRIMARY finite frequently-exists
principle and strict extraction then choose ONE member and ONE infinite
strict subsequence. Original vorticities are retained through actual AE
material decompositions, after tested integrability is proved.

This selected-geometry leaf exposes isolation explicitly. The final
source consequence must derive isolation and positive time from actual
source6.7 data and the proved shape statistic, rather than assume them.
Actual construction of those finite instability families is separate.
-/

noncomputable section
namespace EulerLean.Patch.FiniteSignedPatchTests
open Set Filter MeasureTheory LocalizedSignedPatchTest
open scoped Topology

theorem exists_fixed_subsequence {I : Type*} [Finite I] (P : ℕ → I → Prop)
    (h : ∀ n,∃ i,P n i) : ∃ i,∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ n,P (σ n) i := by
  have hf : ∃ᶠn in atTop,∃ i,P n i := (Eventually.of_forall h).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hf
  obtain ⟨σ,hσ,hP⟩ := extraction_of_frequently_atTop hi
  exact ⟨i,σ,hσ,hP⟩

theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ S : Set Plane,
    S.Finite ∧ S ⊆ Metric.closedBall (1 : Plane) (1/4) ∧
    ∀ b ∈ Metric.closedBall (1 : Plane) (1/4),∃ ξ ∈ S,dist b ξ ≤ δ/32 := by
  obtain ⟨S,hS,hFin,hcover⟩ := (isCompact_closedBall (1 : Plane) (1/4)).finite_cover_balls
    (by positivity : 0 < δ/32)
  refine ⟨S,hFin,hS,?_⟩
  intro b hb
  obtain ⟨ξ,hξ,hbξ⟩ := mem_iUnion₂.mp (hcover hb)
  exact ⟨ξ,hξ,hbξ.le⟩

theorem fixed_signed_test {δ Γ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hΓ : 0 ≤ Γ)
    {ε : Fin 4 → ℝ} (hε : ∀ j,ε j^2=1)
    {b c : ℕ → Fin 4 → Plane} {μ ν : ℕ → Fin 4 → Plane → ℝ}
    (hμ : ∀ n j,Integrable (μ n j) volume) (hν : ∀ n j,Integrable (ν n j) volume)
    (hμpos : ∀ n j,∀ᵐx∂(volume : Measure Plane),0 ≤ μ n j x)
    (hνpos : ∀ n j,∀ᵐx∂(volume : Measure Plane),0 ≤ ν n j x)
    (hmass : ∀ n j,(∫x,μ n j x)=1)
    (hsμ : ∀ n j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (b n j) (δ/8) → μ n j x=0)
    (hsν : ∀ n j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (c n j) (δ/8) → ν n j x=0)
    {g₁ g₂ ω₁ ω₂ : ℕ → Plane → ℝ}
    (hg₁ : ∀ n,Integrable (g₁ n) volume) (hg₂ : ∀ n,Integrable (g₂ n) volume)
    (hsg₁ : ∀ n,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → g₁ n x=0)
    (hsg₂ : ∀ n,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → g₂ n x=0)
    (hω₁ : ∀ n,ω₁ n=ᵐ[volume](fun x=>core Γ ε (μ n) x+g₁ n x))
    (hω₂ : ∀ n,ω₂ n=ᵐ[volume](fun x=>core Γ ε (ν n) x+g₂ n x))
    (hb : ∀ n i,b n i ∈ Metric.closedBall (1 : Plane) (1/4))
    (hsep : ∀ n i j, ε j ≠ ε i → δ ≤ dist (b n i) (b n j))
    (hiso : ∀ n,∃ i,∀ j,ε j=ε i → δ ≤ dist (b n i) (c n j)) :
    ∃ φ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ n,
        Integrable (fun x=>φ x*(ω₁ (σ n) x-ω₂ (σ n) x)) volume ∧
          Γ ≤ ∫x,φ x*(ω₁ (σ n) x-ω₂ (σ n) x) := by
  obtain ⟨S,hFin,hS,hcover⟩ := exists_net hδ
  let : Fintype S := hFin.fintype
  let Φ (a : S × Fin 4) := test hδ a.1.val (ε a.2)
  let P (n : ℕ) (a : S × Fin 4) : Prop :=
    Integrable (fun x=>Φ a x*(ω₁ n x-ω₂ n x)) volume ∧ Γ ≤ ∫x,Φ a x*(ω₁ n x-ω₂ n x)
  have hP (n : ℕ) : ∃ a,P n a := by
    obtain ⟨i,hi⟩ := hiso n
    obtain ⟨ξ,hξ,hnear⟩ := hcover _ (hb n i)
    refine ⟨(⟨ξ,hξ⟩,i),?_⟩
    have hh := signed_full_gap hδ hδ1 hΓ (hS hξ) hε (hμ n) (hν n)
      (hμpos n) (hνpos n) (hsμ n) (hsν n) (hg₁ n) (hg₂ n) (hsg₁ n) (hsg₂ n)
      i (hmass n i) hnear (hsep n i) hi
    have he : (fun x=>Φ (⟨ξ,hξ⟩,i) x*(ω₁ n x-ω₂ n x))=ᵐ[volume]
        (fun x=>test hδ ξ (ε i) x*((core Γ ε (μ n) x+g₁ n x)-(core Γ ε (ν n) x+g₂ n x))) := by
      filter_upwards [hω₁ n,hω₂ n] with x hx₁ hx₂
      simp only [Φ,hx₁,hx₂]
    exact ⟨hh.1.congr he.symm,by simpa only [integral_congr_ae he] using hh.2⟩
  obtain ⟨a,σ,hσ,hAll⟩ := exists_fixed_subsequence P hP
  refine ⟨Φ a,(test_regular hδ a.1.val (ε a.2)).1,(test_regular hδ a.1.val (ε a.2)).2,
    σ,hσ,hAll⟩

end EulerLean.Patch.FiniteSignedPatchTests
