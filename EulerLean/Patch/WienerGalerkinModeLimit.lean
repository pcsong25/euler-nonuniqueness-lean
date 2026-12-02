/-
Actual eventual finite-band masks along ONE strict Galerkin subsequence.
Each fixed high physical mode is retained eventually, while every source
low mode stays zero. Genuine uniform coefficient convergence therefore
passes through the literal finite high-band projection, with no modewise
subsequence choice. This is the algebraic mask step for the source PDF86
coefficient equation limit; no derivative or limit PDE is assumed.
-/
import EulerLean.Patch.WienerSelfCoefficientLimit

noncomputable section
namespace EulerLean.Patch.WienerGalerkinModeLimit
open Set Filter Metric WienerFiniteHighBand
open scoped Topology

theorem eventually_band (φ : ℕ → ℕ) (hφ : StrictMono φ) (m : ℤ) :
    ∀ᶠ n in atTop,m∈band (φ n) ↔ 2≤|(m:ℝ)| := by
  filter_upwards [eventually_ge_atTop m.natAbs] with n hn
  have hh : (m.natAbs:ℝ)≤(φ n:ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
  have hm : |(m:ℝ)|≤(φ n:ℝ) := by simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  simp only [mem_band_iff,hm,and_true]

theorem uniform_truncate_mode {α : Type*} (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {F : ℕ → α → ℤ → ℂ} {f : α → ℤ → ℂ}
    (hu : ∀ m,TendstoUniformly (fun n a => F n a m) (fun a => f a m) atTop) (m : ℤ) :
    TendstoUniformly (fun n a => truncate (φ n) (F n a) m)
      (fun a => if 2≤|(m:ℝ)| then f a m else 0) atTop := by
  by_cases hm : 2≤|(m:ℝ)|
  · intro U hU
    filter_upwards [hu m U hU,eventually_band φ hφ m] with n hn hmem
    intro a
    simpa only [truncate,indicator_of_mem (hmem.mpr hm),if_pos hm] using hn a
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [] with n
    intro a
    have hn : m∉band (φ n) := fun hh => hm ((mem_band_iff _ _).mp hh).1
    simpa only [truncate,indicator_of_notMem hn,if_neg hm,dist_self] using hε

end EulerLean.Patch.WienerGalerkinModeLimit
