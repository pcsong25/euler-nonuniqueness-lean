import EulerLean.Patch.ShapeStatisticSeparation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Genuine signed localization of a selected physical patch

Source PDF74, the finite-family observable argument in Proposition6.10.
The actual positive smooth bump is one on the closed delta/4 ball and
zero outside the open delta/2 ball. A delta/32-close node therefore makes
it one on the entire selected delta/8-carrier. True centroid separation
excludes opposite-sign perturbed carriers; true isolation excludes
same-sign reference carriers. Other reference contributions have the
opposite sign, so subtraction ADDS a nonnegative amount.

Both positive normalized core families are genuine L1 functions. Every
weighted test product and finite signed sum is proved integrable BEFORE
integral comparison. The selected component contributes its actual mass
Gamma. Higher-level signed backgrounds supported near the origin vanish
under the same bump, proved by actual geometry of the two fixed quarter
balls. No absolute-value gap replaces the signed inequality.

These are explicit selected-time physical density data; actual finite
instability families, the uniform fixed net and infinite fixed-test
selection are separate. No PDE, localization, tested integrability,
background cancellation or signed pairing conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.LocalizedSignedPatchTest
open Set Filter MeasureTheory
open scoped Topology

def bump {δ : ℝ} (hδ : 0 < δ) (ξ : Plane) : ContDiffBump ξ where
  rIn := δ/4
  rOut := δ/2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def test {δ : ℝ} (hδ : 0 < δ) (ξ : Plane) (s : ℝ) (x : Plane) : ℝ := s*bump hδ ξ x

theorem test_regular {δ : ℝ} (hδ : 0 < δ) (ξ : Plane) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (test hδ ξ s) ∧ HasCompactSupport (test hδ ξ s) := by
  exact ⟨contDiff_const.mul (bump hδ ξ).contDiff,(bump hδ ξ).hasCompactSupport.mul_left⟩

theorem integrable_test_mul {δ : ℝ} (hδ : 0 < δ) (ξ : Plane) (s : ℝ)
    {f : Plane → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => test hδ ξ s x*f x) volume := by
  have hi : Integrable (fun x => bump hδ ξ x*f x) volume :=
    hf.bdd_mul (bump hδ ξ).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (bump hδ ξ).nonneg] using (bump hδ ξ).le_one)
  simpa only [test,mul_assoc] using hi.const_mul s

theorem one_on_selected {δ : ℝ} (hδ : 0 < δ) {ξ b x : Plane}
    (hnear : dist b ξ ≤ δ/32) (hx : x ∈ Metric.closedBall b (δ/8)) :
    bump hδ ξ x=1 := by
  apply (bump hδ ξ).one_of_mem_closedBall
  change dist x ξ ≤ δ/4
  have hh := dist_triangle x b ξ
  have hhx : dist x b ≤ δ/8 := hx
  linarith

theorem zero_on_distant {δ : ℝ} (hδ : 0 < δ) {ξ b c x : Plane}
    (hnear : dist b ξ ≤ δ/32) (hfar : δ ≤ dist b c)
    (hx : x ∈ Metric.closedBall c (δ/8)) : bump hδ ξ x=0 := by
  apply (bump hδ ξ).zero_of_le_dist
  change δ/2 ≤ dist x ξ
  have hh := dist_triangle b ξ x
  have hh' := dist_triangle b x c
  have hxc : dist x c ≤ δ/8 := hx
  rw [dist_comm ξ x] at hh
  linarith

theorem zero_on_origin_ball {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) {ξ x : Plane}
    (hξ : ξ ∈ Metric.closedBall (1 : Plane) (1/4))
    (hx : x ∈ Metric.closedBall (0 : Plane) (1/4)) : bump hδ ξ x=0 := by
  apply (bump hδ ξ).zero_of_le_dist
  change δ/2 ≤ dist x ξ
  have h1 := dist_triangle (0 : Plane) x ξ
  have h2 := dist_triangle (0 : Plane) ξ 1
  have hx' : ‖x‖ ≤ 1/4 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hξ' : dist ξ 1 ≤ 1/4 := hξ
  norm_num only [dist_zero_left,norm_one] at h1 h2
  linarith

def core (Γ : ℝ) (ε : Fin 4 → ℝ) (μ : Fin 4 → Plane → ℝ) (x : Plane) : ℝ :=
  ∑ j, (ε j*Γ)*μ j x

theorem integrable_core {Γ : ℝ} {ε : Fin 4 → ℝ} {μ : Fin 4 → Plane → ℝ}
    (hμ : ∀ j, Integrable (μ j) volume) : Integrable (core Γ ε μ) volume := by
  exact integrable_finsetSum _ (fun j _ => (hμ j).const_mul _)

theorem signed_core_gap {δ Γ : ℝ} (hδ : 0 < δ) (hΓ : 0 ≤ Γ)
    {ξ : Plane} {b c : Fin 4 → Plane} {ε : Fin 4 → ℝ} (hε : ∀ j,ε j^2=1)
    {μ ν : Fin 4 → Plane → ℝ} (hμ : ∀ j,Integrable (μ j) volume)
    (hν : ∀ j,Integrable (ν j) volume)
    (hμpos : ∀ j,∀ᵐx∂(volume : Measure Plane),0 ≤ μ j x)
    (hνpos : ∀ j,∀ᵐx∂(volume : Measure Plane),0 ≤ ν j x)
    (hsμ : ∀ j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (b j) (δ/8) → μ j x=0)
    (hsν : ∀ j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (c j) (δ/8) → ν j x=0)
    (i : Fin 4) (hmass : (∫x,μ i x)=1) (hnear : dist (b i) ξ ≤ δ/32)
    (hsep : ∀ j, ε j ≠ ε i → δ ≤ dist (b i) (b j))
    (hiso : ∀ j, ε j=ε i → δ ≤ dist (b i) (c j)) :
    Integrable (fun x=>test hδ ξ (ε i) x*(core Γ ε μ x-core Γ ε ν x)) volume ∧
      Γ ≤ ∫x,test hδ ξ (ε i) x*(core Γ ε μ x-core Γ ε ν x) := by
  have hI : Integrable (fun x=>test hδ ξ (ε i) x*(core Γ ε μ x-core Γ ε ν x)) volume :=
    integrable_test_mul hδ ξ (ε i)
      ((integrable_core (Γ:=Γ) (ε:=ε) hμ).sub (integrable_core (Γ:=Γ) (ε:=ε) hν))
  refine ⟨hI,?_⟩
  have hp : ∀ᵐx∂(volume : Measure Plane), Γ*μ i x ≤
      test hδ ξ (ε i) x*(core Γ ε μ x-core Γ ε ν x) := by
    filter_upwards [ae_all_iff.mpr hμpos,ae_all_iff.mpr hνpos,
      ae_all_iff.mpr hsμ,ae_all_iff.mpr hsν] with x hpμ hpν hxμ hxν
    have hbpos := (bump hδ ξ).nonneg' x
    have own : test hδ ξ (ε i) x*((ε i*Γ)*μ i x)=Γ*μ i x := by
      by_cases hz : μ i x=0
      · simp only [hz,mul_zero]
      · have hxb : x ∈ Metric.closedBall (b i) (δ/8) := by
          by_contra hn
          exact hz (hxμ i hn)
        have hb1 := one_on_selected hδ hnear hxb
        dsimp only [test]
        rw [hb1,mul_one]
        calc
          _ = ε i^2*(Γ*μ i x) := by ring
          _ = _ := by rw [hε i,one_mul]
    have plus (j : Fin 4) : 0 ≤ test hδ ξ (ε i) x*((ε j*Γ)*μ j x) := by
      by_cases he : ε j=ε i
      · dsimp only [test]
        rw [he]
        have hh : ε i*bump hδ ξ x*((ε i*Γ)*μ j x)=bump hδ ξ x*(Γ*μ j x) := by
          calc
            _ = ε i^2*(bump hδ ξ x*(Γ*μ j x)) := by ring
            _ = _ := by rw [hε i,one_mul]
        rw [hh]
        exact mul_nonneg hbpos (mul_nonneg hΓ (hpμ j))
      · by_cases hz : μ j x=0
        · simp only [hz,mul_zero,le_refl]
        · have hxb : x ∈ Metric.closedBall (b j) (δ/8) := by
            by_contra hn
            exact hz (hxμ j hn)
          have hb0 := zero_on_distant hδ hnear (hsep j he) hxb
          simp only [test,hb0,mul_zero,zero_mul,le_refl]
    have minus (j : Fin 4) : test hδ ξ (ε i) x*((ε j*Γ)*ν j x) ≤ 0 := by
      by_cases he : ε j=ε i
      · by_cases hz : ν j x=0
        · simp only [hz,mul_zero,le_refl]
        · have hxc : x ∈ Metric.closedBall (c j) (δ/8) := by
            by_contra hn
            exact hz (hxν j hn)
          have hb0 := zero_on_distant hδ hnear (hiso j he) hxc
          simp only [test,hb0,mul_zero,zero_mul,le_refl]
      · have hn : ε j= -ε i :=
          ((sq_eq_sq_iff_eq_or_eq_neg.mp ((hε j).trans (hε i).symm)).resolve_left he)
        dsimp only [test]
        rw [hn]
        have hh : ε i*bump hδ ξ x*((-ε i*Γ)*ν j x)= -(bump hδ ξ x*(Γ*ν j x)) := by
          calc
            _ = -(ε i^2*(bump hδ ξ x*(Γ*ν j x))) := by ring
            _ = _ := by rw [hε i,one_mul]
        rw [hh]
        exact neg_nonpos.mpr (mul_nonneg hbpos (mul_nonneg hΓ (hpν j)))
    have hplus := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ)=>plus j) (Finset.mem_univ i)
    have hminus := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ)=>minus j)
    rw [own] at hplus
    rw [mul_sub,core,core,Finset.mul_sum,Finset.mul_sum]
    linarith
  have hh := integral_mono_ae ((hμ i).const_mul Γ) hI hp
  have hm : (∫x,Γ*μ i x)=Γ := by rw [integral_const_mul,hmass,mul_one]
  rw [hm] at hh
  exact hh

theorem test_mul_background_zero {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8)
    {ξ : Plane} (hξ : ξ ∈ Metric.closedBall (1 : Plane) (1/4)) (s : ℝ)
    {g : Plane → ℝ}
    (hg : ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → g x=0) :
    (fun x=>test hδ ξ s x*g x)=ᵐ[volume]0 := by
  filter_upwards [hg] with x hx
  by_cases hxb : x ∈ Metric.closedBall (0 : Plane) (1/4)
  · simp only [test,zero_on_origin_ball hδ hδ1 hξ hxb,mul_zero,zero_mul,Pi.zero_apply]
  · simp only [hx hxb,mul_zero,Pi.zero_apply]

theorem signed_full_gap {δ Γ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hΓ : 0 ≤ Γ)
    {ξ : Plane} (hξ : ξ ∈ Metric.closedBall (1 : Plane) (1/4))
    {b c : Fin 4 → Plane} {ε : Fin 4 → ℝ} (hε : ∀ j,ε j^2=1)
    {μ ν : Fin 4 → Plane → ℝ} (hμ : ∀ j,Integrable (μ j) volume)
    (hν : ∀ j,Integrable (ν j) volume)
    (hμpos : ∀ j,∀ᵐx∂(volume : Measure Plane),0 ≤ μ j x)
    (hνpos : ∀ j,∀ᵐx∂(volume : Measure Plane),0 ≤ ν j x)
    (hsμ : ∀ j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (b j) (δ/8) → μ j x=0)
    (hsν : ∀ j,∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (c j) (δ/8) → ν j x=0)
    {g₁ g₂ : Plane → ℝ} (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hsg₁ : ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → g₁ x=0)
    (hsg₂ : ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → g₂ x=0)
    (i : Fin 4) (hmass : (∫x,μ i x)=1) (hnear : dist (b i) ξ ≤ δ/32)
    (hsep : ∀ j, ε j ≠ ε i → δ ≤ dist (b i) (b j))
    (hiso : ∀ j, ε j=ε i → δ ≤ dist (b i) (c j)) :
    Integrable (fun x=>test hδ ξ (ε i) x*((core Γ ε μ x+g₁ x)-(core Γ ε ν x+g₂ x))) volume ∧
      Γ ≤ ∫x,test hδ ξ (ε i) x*((core Γ ε μ x+g₁ x)-(core Γ ε ν x+g₂ x)) := by
  have hgap := signed_core_gap hδ hΓ hε hμ hν hμpos hνpos hsμ hsν i hmass hnear hsep hiso
  have hI : Integrable (fun x=>test hδ ξ (ε i) x*((core Γ ε μ x+g₁ x)-(core Γ ε ν x+g₂ x))) volume :=
    integrable_test_mul hδ ξ (ε i)
      (((integrable_core (Γ:=Γ) (ε:=ε) hμ).add hg₁).sub ((integrable_core (Γ:=Γ) (ε:=ε) hν).add hg₂))
  have hz₁ := test_mul_background_zero hδ hδ1 hξ (ε i) hsg₁
  have hz₂ := test_mul_background_zero hδ hδ1 hξ (ε i) hsg₂
  refine ⟨hI,?_⟩
  have he : (fun x=>test hδ ξ (ε i) x*((core Γ ε μ x+g₁ x)-(core Γ ε ν x+g₂ x)))=ᵐ[volume]
      (fun x=>test hδ ξ (ε i) x*(core Γ ε μ x-core Γ ε ν x)) := by
    filter_upwards [hz₁,hz₂] with x hx₁ hx₂
    change test hδ ξ (ε i) x*g₁ x=0 at hx₁
    change test hδ ξ (ε i) x*g₂ x=0 at hx₂
    nlinarith
  rw [integral_congr_ae he]
  exact hgap.2

end EulerLean.Patch.LocalizedSignedPatchTest
