import EulerLean.Patch.OriginalAmplificationState
import EulerLean.Patch.SignedHierarchyData
import EulerLean.Scales.UniformMargins

/-! Literal original finite data with a Nat center array padded by zero.
The padding is outside the finite signed sum and does not insert disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFiniteFamilyData
open Set Filter MeasureTheory Euler Vortex Scales Compactness
open OriginalAmplificationState
open scoped ENNReal Topology

def branchMode : Branch → Fin 2
  | .quiet => 0
  | .trig => 1

def initialDatum {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) : Branch → Plane → ℝ
  | .quiet => QuietHierarchyEulerParameterFamily.initial s.q s.L s.B f.p
  | .trig => TriggeredHierarchyInitialData.initial s.q s.L s.B f.p (s.u 0) ψ

def evolution {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) : (κ : Branch) → LagrangianEulerEvolution s.q hq₀ (initialDatum f ψ κ)
  | .quiet => f.quiet f.p
  | .trig => f.triggered ψ

def paddedCenters {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (i : Fin 4) : Plane :=
  if hk : k≤N then match κ with
    | .quiet => QuietHierarchyEulerParameterFamily.centers s.q s.L s.B f.p (⟨k,Nat.lt_succ_of_le hk⟩,i)
    | .trig => TriggeredHierarchyInitialData.centers s.q s.L s.B f.p (s.u 0) ψ (⟨k,Nat.lt_succ_of_le hk⟩,i)
  else 0

def centerBound (v : VortexState) : ℝ := 3+‖ConfigurationField.centralState v.1 v.2‖

theorem evolution_vorticity {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) : (evolution f ψ κ).vorticity=f.vorticities ψ (branchMode κ) := by
  cases κ <;> simp [evolution,FiniteFamily.vorticities,branchMode]

theorem datum_eq_finiteDatum {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) : initialDatum f ψ κ=SignedHierarchyData.finiteDatum s.q s.L (N+1) (paddedCenters f ψ κ) := by
  classical
  funext x
  rw [SignedHierarchyData.finiteDatum_eq_sum]
  cases κ
  · rw [initialDatum,QuietHierarchyFiniteTagDataC1.initial_partition]
    unfold HierarchyVelocitySplitting.density
    apply Finset.sum_congr rfl
    intro k hk
    have hn : k≤N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply Finset.sum_congr rfl
    intro i _
    simp only [QuietHierarchyInitialCarrier.initialTag,dif_pos hn,paddedCenters]
    ring
  · rw [initialDatum,TriggeredHierarchyFiniteTagDataC1.initial_partition]
    unfold HierarchyVelocitySplitting.density
    apply Finset.sum_congr rfl
    intro k hk
    have hn : k≤N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply Finset.sum_congr rfl
    intro i _
    simp only [TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hn,
      TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,paddedCenters]
    ring

theorem centers_eq_below {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (k : ℕ) (hk : k<N) : paddedCenters f ψ .trig k=paddedCenters f ψ .quiet k := by
  funext i
  simp only [paddedCenters,dif_pos hk.le,TriggeredHierarchyInitialData.centers,if_neg hk.ne]

theorem coarsest_centers_eq {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (hN : 0<N) : paddedCenters f ψ .trig 0=paddedCenters f ψ .quiet 0 :=
  centers_eq_below f ψ 0 hN

theorem padded_zero {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (hk : N<k) : paddedCenters f ψ κ k=0 := by
  funext i
  simp only [paddedCenters,dif_neg (Nat.not_le.mpr hk),Pi.zero_apply]

theorem centers_bound {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (hq : 3≤s.q) (hL : 0≤s.L)
    (hWidth : ∀ k:ℕ,s.B*ReferenceBox.width s.q s.L k≤1/16)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (i : Fin 4) : ‖paddedCenters f ψ κ k i‖≤centerBound (s.u 0) := by
  have hC : 3≤centerBound (s.u 0) := le_add_of_nonneg_right (norm_nonneg _)
  by_cases hk : k≤N
  · have hR : R s.L k≤1 := by
      rw [R,Real.exp_le_one_iff]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hL (sq_nonneg (k:ℝ)))
    have hd : d s.q s.L k≤1 := d_le_one hq hL k
    have hRN : ‖(R s.L k:Plane)‖≤1 := by simpa [abs_of_pos (R_pos s.L k)] using hR
    have hQuiet : ‖QuietHierarchyEulerParameterFamily.centers s.q s.L s.B f.p (⟨k,Nat.lt_succ_of_le hk⟩,i)‖≤3 := by
      have hp : |f.p.val ⟨k,Nat.lt_succ_of_le hk⟩|≤1/16 := (f.p.property _).trans (hWidth k)
      have hs := (CenteredGeometry.source_box_geometry 1 _ 0 0 0 (by norm_num) hp (by norm_num) (by norm_num)).2.1 i
      change ‖(R s.L k:Plane)+d s.q s.L k • _‖≤3
      have hb : ‖d s.q s.L k • CenteredGeometry.configuration 1 (f.p.val ⟨k,Nat.lt_succ_of_le hk⟩) 0 0 0 i‖≤2 := by
        rw [norm_smul,Real.norm_of_nonneg (d_pos s.q s.L k).le]
        exact (mul_le_mul_of_nonneg_left hs (d_pos s.q s.L k).le).trans (by linarith only [hd])
      exact (norm_add_le _ _).trans (by linarith only [hRN,hb])
    cases κ
    · simpa only [paddedCenters,dif_pos hk] using hQuiet.trans hC
    · simp only [paddedCenters,dif_pos hk,TriggeredHierarchyInitialData.centers]
      split_ifs with he
      · have hN : k=N := he
        subst k
        have hv : ‖rotation (Circle.exp ψ) (ConfigurationField.centralState (s.u 0).1 (s.u 0).2 i)‖≤
            ‖ConfigurationField.centralState (s.u 0).1 (s.u 0).2‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact norm_le_pi_norm _ i
        have hs : ‖d s.q s.L N • rotation (Circle.exp ψ) (ConfigurationField.centralState (s.u 0).1 (s.u 0).2 i)‖≤
            ‖ConfigurationField.centralState (s.u 0).1 (s.u 0).2‖ := by
          rw [norm_smul,Real.norm_of_nonneg (d_pos s.q s.L N).le]
          exact (mul_le_mul_of_nonneg_left hv (d_pos s.q s.L N).le).trans
            (mul_le_of_le_one_left (norm_nonneg _) hd)
        exact (norm_add_le _ _).trans (by dsimp only [centerBound];linarith only [hRN,hs])
      · exact hQuiet.trans hC
  · simp only [paddedCenters,dif_neg hk,norm_zero]
    exact zero_le_three.trans hC

end EulerLean.Patch.OriginalFiniteFamilyData
