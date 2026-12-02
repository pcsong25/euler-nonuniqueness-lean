import EulerLean.Patch.FiniteDiskBounds

/-!
# Literal finite disk data discharge their continuity inputs

Source PDF67–68, the initial-data step of Corollary6.6. Fixed finite radii
and signed strengths give the ORIGINAL raw finite sum of translated
normalized disk densities. Convergence of all centers gives actual L1
and Lq class convergence by the proved primary translation-continuity
argument. Genuine bounded ranges of those convergent quotient classes
supply common finite norm bounds; there is no assigned data-continuity
or numerical norm certificate.

A genuine bound on the convergent finite vector of centers, plus the
fixed radii, supplies ONE compact closed carrier for every datum and the
limit. Pointwise vanishing precedes closure of topological support.
The center-independent actual raw ENNReal top bound is finite before its
real value is bounded. All MemLp classes therefore precede their norm
and quotient uses.

The inputs theorem supplies all finite-data analytic hypotheses used by
the bounded Euler/tag continuity components. It needs no disjointness
(the source's disjoint fixed disks are included), current flow, current
tag support, or solution-continuity oracle. The complete finite-family
and simultaneous multi-centroid crossing packaging is separate.
-/

noncomputable section
namespace EulerLean.Patch.FiniteDiskDataContinuity
open Set Filter MeasureTheory Euler Compactness Metric TranslatedDiskLp
open scoped Topology ENNReal

lemma uniform_norm_of_initial {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (h : InitialLpConvergence f g p hp) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (eLpNorm (f n) p volume).toReal ≤ B := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨B,hB⟩ := (isBounded_range_of_tendsto
    (fun n ↦ (h.sequence_memLp n).toLp (f n)) h.tendsto).exists_norm_le
  refine ⟨max B 0,le_max_right _ _,fun n ↦ ?_⟩
  have hh := (hB ((h.sequence_memLp n).toLp (f n)) (mem_range_self n)).trans (le_max_left B 0)
  simpa only [Lp.norm_toLp] using hh

lemma common_carrier {J : Type*} [Fintype J] (η Γ : J → ℝ)
    {cn : ℕ → J → Plane} {c : J → Plane} (hc : Tendsto cn atTop (𝓝 c)) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ n, tsupport (finiteDensity Finset.univ η Γ (cn n)) ⊆ closedBall (0 : Plane) R) ∧
      tsupport (finiteDensity Finset.univ η Γ c) ⊆ closedBall (0 : Plane) R := by
  classical
  obtain ⟨B,hB⟩ := (isBounded_range_of_tendsto cn hc).exists_norm_le
  let D := max (max B ‖c‖) 0
  let a := ∑ j, max (η j) 0
  have hD : 0 ≤ D := le_max_right _ _
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _)
  have hra (j : J) : η j ≤ a :=
    (le_max_left _ _).trans (Finset.single_le_sum (fun k _ ↦ le_max_right (η k) 0) (Finset.mem_univ j))
  have hcn (n : ℕ) (j : J) : ‖cn n j‖ ≤ D :=
    (norm_le_pi_norm (cn n) j).trans ((hB (cn n) (mem_range_self n)).trans
      ((le_max_left B ‖c‖).trans (le_max_left _ _)))
  have hcc (j : J) : ‖c j‖ ≤ D :=
    (norm_le_pi_norm c j).trans ((le_max_right B ‖c‖).trans (le_max_left _ _))
  have hs (d : J → Plane) (hd : ∀ j, ‖d j‖ ≤ D) :
      tsupport (finiteDensity Finset.univ η Γ d) ⊆ closedBall (0 : Plane) (D+a) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hout
    exact hx (FiniteDiskBounds.zero_outside Finset.univ η Γ d
      (fun j _ ↦ hd j) (fun j _ ↦ hra j) x hout)
  exact ⟨D+a,add_nonneg hD ha,fun n ↦ hs (cn n) (hcn n),hs c hcc⟩

theorem inputs {J : Type*} [Fintype J] (η Γ : J → ℝ) {q : ℝ} (hq : 1 < q)
    {cn : ℕ → J → Plane} {c : J → Plane} (hc : Tendsto cn atTop (𝓝 c)) :
    InitialLpConvergence (fun n ↦ finiteDensity Finset.univ η Γ (cn n))
      (finiteDensity Finset.univ η Γ c) 1 le_rfl ∧
    InitialLpConvergence (fun n ↦ finiteDensity Finset.univ η Γ (cn n))
      (finiteDensity Finset.univ η Γ c) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) ∧
    (∀ n, MemLp (finiteDensity Finset.univ η Γ (cn n)) ⊤ volume) ∧
    MemLp (finiteDensity Finset.univ η Γ c) ⊤ volume ∧
    HasCompactSupport (finiteDensity Finset.univ η Γ c) ∧
    ∃ R M L : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ 0 ≤ L ∧
      (∀ n, tsupport (finiteDensity Finset.univ η Γ (cn n)) ⊆ closedBall (0 : Plane) R) ∧
      (∀ n, (eLpNorm (finiteDensity Finset.univ η Γ (cn n)) 1 volume).toReal +
        (eLpNorm (finiteDensity Finset.univ η Γ (cn n)) (ENNReal.ofReal q) volume).toReal ≤ M) ∧
      (∀ n, (eLpNorm (finiteDensity Finset.univ η Γ (cn n)) 1 volume).toReal +
        (eLpNorm (finiteDensity Finset.univ η Γ (cn n)) ⊤ volume).toReal ≤ L) := by
  classical
  have h1 := initial_convergence Finset.univ η Γ le_rfl (by simp) hc
  have hq' := initial_convergence Finset.univ η Γ (one_le_ofReal_of_one_lt hq) (by simp) hc
  obtain ⟨B₁,hB₁,hb₁⟩ := uniform_norm_of_initial h1
  obtain ⟨Bq,hBq,hbq⟩ := uniform_norm_of_initial hq'
  obtain ⟨R,hR,hs,hsc⟩ := common_carrier η Γ hc
  let U := ∑ j, |Γ j| * (Real.pi * (η j)^2)⁻¹
  have hU : 0 ≤ U := Finset.sum_nonneg (fun j _ ↦ by positivity)
  have hbTop (n : ℕ) : (eLpNorm (finiteDensity Finset.univ η Γ (cn n)) ⊤ volume).toReal ≤ U :=
    ENNReal.toReal_le_of_le_ofReal hU (FiniteDiskBounds.memLp_top_bound Finset.univ η Γ (cn n))
  refine ⟨h1,hq',fun n ↦ memLp_finiteDensity Finset.univ η Γ (cn n) ⊤,
    memLp_finiteDensity Finset.univ η Γ c ⊤,?_,R,B₁+Bq,B₁+U,hR,add_nonneg hB₁ hBq,
    add_nonneg hB₁ hU,hs,fun n ↦ add_le_add (hb₁ n) (hbq n),fun n ↦ add_le_add (hb₁ n) (hbTop n)⟩
  exact (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _) hsc

end EulerLean.Patch.FiniteDiskDataContinuity
