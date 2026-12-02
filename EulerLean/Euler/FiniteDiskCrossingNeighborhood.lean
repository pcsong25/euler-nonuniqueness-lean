import EulerLean.Euler.FiniteDiskParameterContinuity
import EulerLean.Foundation.ParameterCrossing

/-!
# Actual continuous local exit maps for the full finite Euler configuration

Source PDF67–68, the parameter-neighborhood form of Corollary6.6 used by
the finite exit maps in Section6.2. Fixed literal disk radii/strengths,
a continuous center map and ANY chosen family of actual Euler evolutions
are the physical inputs. The parameter space may be any sequential space,
so no extension outside a compact disjoint-center parameter subtype is
required. Actual material tags use the ORIGINAL stored inverse.

For every parameter and ALL tags simultaneously, genuine transported-disk
calculus DERIVES one full-configuration C1 extension and its original
velocity-average jet at every closed physical time. The extensions are
chosen BEFORE the section. The certified whole-family Euler continuity
then DERIVES literal continuity of BOTH compact-time paths for every fixed
C1 section: actual values and actual derivatives. No centroid C1,
convergence, current carrier, derivative-path continuity or flow oracle
is assumed.

At an actual interior transverse zero, the proved primary MVT/IVT helper
DERIVES an open parameter neighborhood, one common interior time interval,
UNIQUE actual original-centroid crossing for EVERY parameter there, and
a genuine continuous root selection throughout that neighborhood. Its
value at the base is the original crossing time. No crossing map, hitting
time, interval, future exit, or selection-continuity premise is supplied.
Endpoint persistence and the finite shooting construction remain separate.
-/

noncomputable section
namespace EulerLean.Euler.FiniteDiskCrossingNeighborhood
open Set Filter MeasureTheory Compactness
open scoped Topology ENNReal
local notation "Time" => Icc (0 : ℝ) 1

section Actual
variable {Param J : Type*} [TopologicalSpace Param] [SequentialSpace Param] [Fintype J]
    (η Γ : J → ℝ) (hη : ∀ j, 0 < η j) {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q)
    (centers : Param → J → Plane) (hcenters : Continuous centers)
    (e : ∀ a : Param, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (centers a)))
include η Γ hη hq centers hcenters e

theorem exists_configuration_paths :
    ∃ B : Param → ℝ → J → Plane, ∃ hB : ∀ a, ContDiff ℝ 1 (B a),
      (∀ a t, t ∈ Icc (0 : ℝ) 1 → B a t =
        fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) t x • x) ∧
      (∀ a t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (B a)
        (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) t x • (e a).velocity t x) t) ∧
      ∀ H : (J → Plane) → ℝ, ∀ hH : ContDiff ℝ 1 H,
        Continuous (ParameterCrossing.valuePath (a:=0) (b:=1) (fun a ↦ H ∘ B a)
          (fun a ↦ hH.comp (hB a))) ∧
        Continuous (ParameterCrossing.derivativePath (a:=0) (b:=1) (fun a ↦ H ∘ B a)
          (fun a ↦ hH.comp (hB a))) := by
  classical
  have hEach (a : Param) (j : J) := TaggedCentroidC1.exists_centroid_extension hq (e a)
    (Patch.TranslatedDiskLp.memLp_finiteDensity Finset.univ η Γ (centers a) 1)
    (Patch.TranslatedDiskLp.memLp_finiteDensity Finset.univ η Γ (centers a) ⊤)
    (hη j) (centers a j) (FiniteDiskEulerContinuity.tag_transport (e a) (η j) (centers a j))
  choose Bj hBj hBje hBjd hBjOn using hEach
  let B (a : Param) (t : ℝ) (j : J) := Bj a j t
  have hB (a : Param) : ContDiff ℝ 1 (B a) := contDiff_pi.mpr (hBj a)
  have hBe (a : Param) (t : ℝ) (htt : t ∈ Icc (0 : ℝ) 1) : B a t =
      fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) t x • x :=
    funext (fun j ↦ hBje a j t htt)
  have hBd (a : Param) (t : ℝ) (htt : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (B a)
      (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) t x • (e a).velocity t x) t :=
    hasDerivAt_pi.mpr (fun j ↦ hBjd a j t htt)
  refine ⟨B,hB,hBe,hBd,?_⟩
  intro H hH
  have hseq (an : ℕ → Param) (a : Param) (ha : Tendsto an atTop (𝓝 a)) :
      TendstoUniformlyOn (fun n ↦ H ∘ B (an n)) (H ∘ B a) atTop (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n ↦ deriv (H ∘ B (an n))) (deriv (H ∘ B a)) atTop (Icc (0 : ℝ) 1) := by
    obtain ⟨An,A,hAn,hA,hAne,hAe,hAnd,hAd,hF,hD⟩ :=
      (FiniteDiskEulerContinuity.canonical_tags η Γ hη hq ((hcenters.tendsto a).comp ha)
        (fun n ↦ e (an n)) (e a)).centroid_extensions
    have hValues : TendstoUniformlyOn (fun n ↦ B (an n)) (B a) atTop (Icc (0 : ℝ) 1) :=
      (hF.congr (Eventually.of_forall (fun n t htt ↦ (hAne n t htt).trans (hBe (an n) t htt).symm))).congr_right
        (fun t htt ↦ (hAe t htt).trans (hBe a t htt).symm)
    have hDerivatives : TendstoUniformlyOn (fun n ↦ deriv (B (an n))) (deriv (B a)) atTop (Icc (0 : ℝ) 1) :=
      (hD.congr (Eventually.of_forall (fun n t htt ↦
        (hAnd n t htt).deriv.trans (hBd (an n) t htt).deriv.symm))).congr_right
        (fun t htt ↦ (hAd t htt).deriv.trans (hBd a t htt).deriv.symm)
    exact TaggedTransverseCrossing.uniform_section (fun n ↦ hB (an n)) (hB a) hH hValues hDerivatives
  constructor
  · apply continuous_iff_seqContinuous.mpr
    intro an a ha
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hseq an a ha).1
  · apply continuous_iff_seqContinuous.mpr
    intro an a ha
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hseq an a ha).2

/-- One open neighborhood and an actually continuous root for the FULL centroid configuration. -/
theorem local_crossings {H : (J → Plane) → ℝ} (hH : ContDiff ℝ 1 H) {a₀ : Param} {t : ℝ}
    (htt : t ∈ Ioo (0 : ℝ) 1)
    (hz : H (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a₀) (η j) (centers a₀ j) t x • x) = 0)
    (hd : fderiv ℝ H (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a₀) (η j) (centers a₀ j) t x • x)
      (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a₀) (η j) (centers a₀ j) t x • (e a₀).velocity t x) ≠ 0) :
    ∃ l u : ℝ, 0 < l ∧ l < t ∧ t < u ∧ u < 1 ∧
      ∃ N : Set Param, IsOpen N ∧ a₀ ∈ N ∧
        (∀ a ∈ N, ∃! s : ℝ, s ∈ Icc l u ∧ H
          (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) s x • x) = 0) ∧
        ∃ r : Param → ℝ, r a₀ = t ∧ ContinuousOn r N ∧
          ∀ a ∈ N, r a ∈ Icc l u ∧ H
            (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a) (η j) (centers a j) (r a) x • x) = 0 := by
  obtain ⟨B,hB,hBe,hBd,hPaths⟩ := exists_configuration_paths η Γ hη hq centers hcenters e
  have hjet : deriv (H ∘ B a₀) t = fderiv ℝ H
      (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a₀) (η j) (centers a₀ j) t x • x)
      (fun j ↦ ∫ x, FiniteDiskEulerContinuity.tag (e a₀) (η j) (centers a₀ j) t x • (e a₀).velocity t x) := by
    rw [TaggedTransverseCrossing.deriv_section (hB a₀) hH,hBe a₀ t (Ioo_subset_Icc_self htt),
      (hBd a₀ t (Ioo_subset_Icc_self htt)).deriv]
  obtain ⟨l,u,hl,hlt,htu,hu,N,hN,haN,hunique,r,hr0,hrC,hr⟩ := ParameterCrossing.local_selection
    (fun a ↦ hH.comp (hB a)) (hPaths H hH).1 (hPaths H hH).2.continuousAt htt
    (by change H (B a₀ t) = 0; rw [hBe a₀ t (Ioo_subset_Icc_self htt)]; exact hz)
    (by rwa [hjet])
  have hsub : Icc l u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl.le hu.le
  refine ⟨l,u,hl,hlt,htu,hu,N,hN,haN,?_,r,hr0,hrC,?_⟩
  · intro a ha
    obtain ⟨s,hs,huniq⟩ := hunique a ha
    refine ⟨s,⟨hs.1,?_⟩,?_⟩
    · rw [←hBe a s (hsub hs.1)]
      exact hs.2
    · intro v hv
      apply huniq v
      refine ⟨hv.1,?_⟩
      change H (B a v) = 0
      rw [hBe a v (hsub hv.1)]
      exact hv.2
  · intro a ha
    refine ⟨(hr a ha).1,?_⟩
    rw [←hBe a (r a) (hsub (hr a ha).1)]
    exact (hr a ha).2

end Actual
end EulerLean.Euler.FiniteDiskCrossingNeighborhood
