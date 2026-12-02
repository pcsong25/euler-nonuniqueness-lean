import EulerLean.Euler.TaggedTransverseCrossing
import EulerLean.Patch.FiniteDiskDataContinuity
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Simultaneous crossings of a literal finite disk centroid configuration

Source PDF67–68, the simultaneous centroid and section step of
Corollary6.6. The initial vorticities are the ORIGINAL fixed finite signed
sum of normalized translated disks, with fixed radii/strengths and actual
center convergence. The actual finite-data theorem DERIVES all common
norm/carrier/initial-convergence inputs; none is an additional certificate.
All disk tags use the SAME actual stored Euler flow at each parameter.

The genuine scalar-to-finite-product uniform convergence lemma supplies
ONE index bound before ALL tags and physical times. Actual primary finite
Pi calculus combines the derived C1 centroid extensions and their genuine
original velocity averages into C1 configuration curves in Plane^J.
Both values and actual derivatives converge uniformly, with no assumed
centroid jets, product convergence, current supports or time regularity.

For ONE fixed C1 section of the FULL configuration, an actual interior
transverse limiting zero gives a derived common interval, eventual unique
crossings of the ORIGINAL centroid configuration, and convergence of ANY
eventual root selection there. No per-tag section or time retuning occurs.
Only interior crossing persistence is claimed; finite evolution existence
and the remaining combined named Corollary6.6 interface are separate.
-/

noncomputable section
namespace EulerLean.Euler.FiniteDiskCentroidCrossing
open Set Filter MeasureTheory Compactness Metric
open scoped Topology ENNReal

lemma uniform_pi_on {J : Type*} [Fintype J] {E : Type*} [NormedAddCommGroup E]
    {Time : Type*} {s : Set Time} {fn : ℕ → Time → J → E} {f : Time → J → E}
    (h : ∀ j, TendstoUniformlyOn (fun n t ↦ fn n t j) (fun t ↦ f t j) atTop s) :
    TendstoUniformlyOn fn f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hall : ∀ᶠ n in atTop, ∀ j, ∀ t ∈ s, dist (f t j) (fn n t j) < ε :=
    eventually_all.mpr (fun j ↦ Metric.tendstoUniformlyOn_iff.mp (h j) ε hε)
  filter_upwards [hall] with n hn
  intro t ht
  exact (dist_pi_lt_iff hε).mpr (fun j ↦ hn j t ht)

section Actual
variable {J : Type*} [Fintype J] (η Γ : J → ℝ) (hη : ∀ j, 0 < η j)
    {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {cn : ℕ → J → Plane} {c : J → Plane}
    (hc : Tendsto cn atTop (𝓝 c))
    (e : ∀ n, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (cn n)))
    (target : LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ c))
    {μn : ℕ → J → ℝ → Plane → ℝ} {μ : J → ℝ → Plane → ℝ}
    (htn : ∀ n j, Flow.ExactTransport (μn n j) (Patch.TranslatedDiskLp.density (η j) (cn n j)) (e n).flow)
    (ht : ∀ j, Flow.ExactTransport (μ j) (Patch.TranslatedDiskLp.density (η j) (c j)) target.flow)
include η Γ hη hq hc e target htn ht

theorem actual_extensions :
    ∃ Bn : ℕ → ℝ → J → Plane, ∃ B : ℝ → J → Plane,
      (∀ n, ContDiff ℝ 1 (Bn n)) ∧ ContDiff ℝ 1 B ∧
      (∀ n t, t ∈ Icc (0 : ℝ) 1 → Bn n t = fun j ↦ ∫ x, μn n j t x • x) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 → B t = fun j ↦ ∫ x, μ j t x • x) ∧
      (∀ n t, t ∈ Icc (0 : ℝ) 1 →
        HasDerivAt (Bn n) (fun j ↦ ∫ x, μn n j t x • (e n).velocity t x) t) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 →
        HasDerivAt B (fun j ↦ ∫ x, μ j t x • target.velocity t x) t) ∧
      TendstoUniformlyOn Bn B atTop (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n ↦ deriv (Bn n)) (deriv B) atTop (Icc (0 : ℝ) 1) := by
  obtain ⟨h1,hqData,hTop,hνTop,hCS,R,M,L,_,_,_,hs,hM,hL⟩ :=
    Patch.FiniteDiskDataContinuity.inputs η Γ hq₁ hc
  have hf (j : J) := TaggedTransverseCrossing.actual_centroid_extensions
    hq e hTop hs hM hL target hνTop hCS h1 hqData
    ((continuous_apply j).tendsto c |>.comp hc) (hη j) (fun n ↦ htn n j) (ht j)
  choose An A hAn hA hAne hAe hAnd hAd hF hD using hf
  let Bn (n : ℕ) (t : ℝ) (j : J) := An j n t
  let B (t : ℝ) (j : J) := A j t
  have hFC := uniform_pi_on hF
  have hDC := uniform_pi_on hD
  have heqn : (fun n ↦ deriv (Bn n)) = fun n t j ↦ deriv (An j n) t := by
    funext n t
    exact deriv_pi (fun j ↦ (hAn j n).differentiable (by norm_num) t)
  have heq : deriv B = fun t j ↦ deriv (A j) t := by
    funext t
    exact deriv_pi (fun j ↦ (hA j).differentiable (by norm_num) t)
  refine ⟨Bn,B,fun n ↦ contDiff_pi.mpr (fun j ↦ hAn j n),contDiff_pi.mpr hA,
    fun n t htt ↦ funext (fun j ↦ hAne j n t htt),
    fun t htt ↦ funext (fun j ↦ hAe j t htt),
    fun n t htt ↦ hasDerivAt_pi.mpr (fun j ↦ hAnd j n t htt),
    fun t htt ↦ hasDerivAt_pi.mpr (fun j ↦ hAd j t htt),hFC,?_⟩
  rw [heqn,heq]
  exact hDC

/-- One fixed section of the FULL actual centroid configuration, on one derived time interval. -/
theorem actual_crossings {H : (J → Plane) → ℝ} (hH : ContDiff ℝ 1 H) {t : ℝ}
    (htt : t ∈ Ioo (0 : ℝ) 1) (hz : H (fun j ↦ ∫ x, μ j t x • x) = 0)
    (hd : fderiv ℝ H (fun j ↦ ∫ x, μ j t x • x)
      (fun j ↦ ∫ x, μ j t x • target.velocity t x) ≠ 0) :
    ∃ l u : ℝ, 0 < l ∧ l < t ∧ t < u ∧ u < 1 ∧
      (∀ᶠ n in atTop, ∃! s : ℝ, s ∈ Icc l u ∧ H (fun j ↦ ∫ x, μn n j s x • x) = 0) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, r n ∈ Icc l u ∧ H (fun j ↦ ∫ x, μn n j (r n) x • x) = 0) →
        Tendsto r atTop (𝓝 t) := by
  obtain ⟨Bn,B,hBn,hB,hBne,hBe,hBnd,hBd,hF,hD⟩ := actual_extensions η Γ hη hq hc e target htn ht
  have hjet : deriv (H ∘ B) t =
      fderiv ℝ H (fun j ↦ ∫ x, μ j t x • x) (fun j ↦ ∫ x, μ j t x • target.velocity t x) := by
    rw [TaggedTransverseCrossing.deriv_section hB hH,hBe t (Ioo_subset_Icc_self htt),
      (hBd t (Ioo_subset_Icc_self htt)).deriv]
  obtain ⟨hval,hder⟩ := TaggedTransverseCrossing.uniform_section hBn hB hH hF hD
  obtain ⟨l,u,hl,hlt,htu,hu,hr,hconv⟩ := TransverseCrossing.of_deriv_ne_zero
    (fun n ↦ hH.comp (hBn n)) (hH.comp hB) htt
    (by change H (B t) = 0; rw [hBe t (Ioo_subset_Icc_self htt)]; exact hz)
    (by rwa [hjet]) hval hder
  have hsub : Icc l u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl.le hu.le
  refine ⟨l,u,hl,hlt,htu,hu,?_,?_⟩
  · filter_upwards [hr] with n hn
    obtain ⟨s,hs,hunique⟩ := hn
    refine ⟨s,⟨hs.1,?_⟩,?_⟩
    · rw [←hBne n s (hsub hs.1)]
      exact hs.2
    · intro v hv
      apply hunique v
      refine ⟨hv.1,?_⟩
      change H (Bn n v) = 0
      rw [hBne n v (hsub hv.1)]
      exact hv.2
  · intro r hrn
    apply hconv r
    filter_upwards [hrn] with n hn
    refine ⟨hn.1,?_⟩
    change H (Bn n (r n)) = 0
    rw [hBne n (r n) (hsub hn.1)]
    exact hn.2

end Actual
end EulerLean.Euler.FiniteDiskCentroidCrossing
