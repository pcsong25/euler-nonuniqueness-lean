/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
import EulerLean.Euler.OsgoodModulus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A proved Osgood Cauchy criterion for Picard iterates

Adapted from the final Cauchy theorem of the read-only original
`LeanPDE/PDE/Analysis/Calculus/Osgood.lean`,
revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`, SHA-256
`057e67ae3f48d26800df37766e90e23f16715f7e3548852c3cd3e67a4d274b91`.
The Apache attribution is preserved. The inherited scalar parameter `A` is
bound explicitly, since the workspace disables automatic implicit parameters.
The namespace and imports are adapted to
this workspace's earlier adapted scalar Osgood module; no private module is
imported and the original is unchanged. The proof is rechecked under Lean4.33.

This is an analytic criterion. Its recurrence must be proved for actual iterates
before it supplies any trajectory existence statement.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Euler.Osgood

/-- **Cauchy form for iterates.** If the nonnegative functions `D n m ≤ A`, monotone on `[0, T]`,
satisfy `D (n + 1) (m + 1) t ≤ C ∫₀ᵗ φ_A(D n m s) ds`, then `D n m → 0` uniformly on `[0, T]` as
`n, m → ∞`. -/
theorem forall_le_of_le_integral_osgoodModulus (D : ℕ → ℕ → ℝ → ℝ) {A T C : ℝ} (hA : 0 < A)
    (hC : 0 ≤ C) (hmono : ∀ n m, MonotoneOn (D n m) (Icc 0 T))
    (h0 : ∀ n m, ∀ t ∈ Icc 0 T, 0 ≤ D n m t) (hle : ∀ n m, ∀ t ∈ Icc 0 T, D n m t ≤ A)
    (hstep : ∀ n m, ∀ t ∈ Icc 0 T,
      D (n + 1) (m + 1) t ≤ C * ∫ s in (0)..t, osgoodModulus A (D n m s)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T, D n m t ≤ ε := by
  intro ε hε
  by_cases hT : 0 ≤ T
  swap
  · exact ⟨0, fun n _ m _ t ht ↦ absurd (ht.1.trans ht.2) hT⟩
  -- tail suprema
  let ι (n : ℕ) := {p : ℕ × ℕ // n ≤ p.1 ∧ n ≤ p.2}
  have hne (n : ℕ) : Nonempty (ι n) := ⟨⟨(n, n), le_rfl, le_rfl⟩⟩
  let w (n : ℕ) (t : ℝ) : ℝ := ⨆ p : ι n, D p.1.1 p.1.2 t
  have hbdd (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      BddAbove (range fun p : ι n ↦ D p.1.1 p.1.2 t) :=
    ⟨A, by rintro _ ⟨p, rfl⟩; exact hle _ _ t ht⟩
  have hle_w {n m m' : ℕ} (hm : n ≤ m) (hm' : n ≤ m') {t : ℝ} (ht : t ∈ Icc 0 T) :
      D m m' t ≤ w n t :=
    le_ciSup (f := fun p : ι n ↦ D p.1.1 p.1.2 t) (hbdd n ht) ⟨(m, m'), hm, hm'⟩
  have hw_le (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : w n t ≤ A :=
    have := hne n; ciSup_le fun p ↦ hle _ _ t ht
  have hw_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ w n t :=
    (h0 n n t ht).trans (hle_w le_rfl le_rfl ht)
  have hw_mono (n : ℕ) : MonotoneOn (w n) (Icc 0 T) := fun s hs t ht hst ↦
    have := hne n; ciSup_le fun p ↦ (hmono _ _ hs ht hst).trans (hle_w p.2.1 p.2.2 ht)
  have hw_anti {t : ℝ} (ht : t ∈ Icc 0 T) : Antitone fun n ↦ w n t :=
    antitone_nat_of_succ_le fun n ↦ have := hne (n + 1)
      ciSup_le fun p ↦ hle_w (n.le_succ.trans p.2.1) (n.le_succ.trans p.2.2) ht
  have hφmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
      osgoodModulus A a ≤ osgoodModulus A b :=
    monotoneOn_osgoodModulus hA ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  have hwint (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :=
    intervalIntegrable_osgoodModulus_comp hA (hw_mono n) (fun s hs ↦ hw_nonneg n hs)
      (fun s hs ↦ hw_le n hs) le_rfl ht.1 ht.2
  have hw_step (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      w (n + 1) t ≤ C * ∫ s in (0)..t, osgoodModulus A (w n s) := by
    have := hne (n + 1)
    refine ciSup_le ?_
    rintro ⟨⟨a, b⟩, ha, hb⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    refine (hstep (a + n) (b + n) t ht).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_osgoodModulus_comp hA
      (hmono _ _) (h0 _ _) (hle _ _) le_rfl ht.1 ht.2) (hwint n ht) fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact hφmono (h0 _ _ s hs') (hle_w (n.le_add_left a) (n.le_add_left b) hs') (hw_le n hs')
  -- the decreasing limit
  let W (t : ℝ) : ℝ := ⨅ n, w n t
  have hbddW {t : ℝ} (ht : t ∈ Icc 0 T) : BddBelow (range fun n ↦ w n t) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hw_nonneg n ht⟩
  have hW_le {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) : W t ≤ w n t := ciInf_le (hbddW ht) n
  have hW_mono : MonotoneOn W (Icc 0 T) := fun s hs t ht hst ↦
    le_ciInf fun n ↦ (hW_le hs n).trans (hw_mono n hs ht hst)
  have hW_step (t : ℝ) (ht : t ∈ Icc 0 T) :
      W t ≤ C * ∫ s in (0)..t, osgoodModulus A (W s) := by
    have hlim : Tendsto (fun n ↦ C * ∫ s in (0)..t, osgoodModulus A (w n s)) atTop
        (𝓝 (C * ∫ s in (0)..t, osgoodModulus A (W s))) := by
      refine Tendsto.const_mul C <|
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ A)
        (.of_forall fun n ↦ (hwint n ht).def'.aestronglyMeasurable)
        (.of_forall fun n ↦ .of_forall fun s hs ↦ ?_) intervalIntegrable_const
        (.of_forall fun s hs ↦ ?_)
      all_goals
        rw [uIoc_of_le ht.1] at hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      · exact (Real.norm_of_nonneg (osgoodModulus_nonneg (hw_nonneg n hs') (hw_le n hs'))).trans_le
          ((hφmono (hw_nonneg n hs') (hw_le n hs') le_rfl).trans_eq (osgoodModulus_self A))
      · exact ((continuous_osgoodModulus hA).tendsto _).comp
          (tendsto_atTop_ciInf (hw_anti hs') (hbddW hs'))
    exact ge_of_tendsto' hlim fun n ↦ (hW_le ht (n + 1)).trans (hw_step n ht)
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hW_zero := eq_zero_of_le_integral_osgoodModulus hA hC hW_mono
    (fun t ht ↦ le_ciInf fun n ↦ hw_nonneg n ht) (fun t ht ↦ (hW_le ht 0).trans (hw_le 0 ht))
    hW_step T hTmem
  obtain ⟨N, hN⟩ : ∃ N, w N T < ε := exists_lt_of_ciInf_lt (hW_zero.trans_lt hε)
  exact ⟨N, fun n hn m hm t ht ↦
    ((hle_w hn hm ht).trans (hw_mono N ht hTmem ht.2)).trans hN.le⟩

end EulerLean.Euler.Osgood
