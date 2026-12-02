import EulerLean.Patch.CorrectedEnergyStatic

/-!
# Genuine moving point-energy differentiation

Source: page76 before (7.3). Actual noncolliding center derivatives and
actual joint stream derivatives differentiate the unchanged finite point
Hamiltonian minus the stream evaluations. No point-energy derivative is
assumed. The conversion to point velocities is a separate finite identity.
-/

noncomputable section

namespace EulerLean.Patch.PointEnergyDerivative

open Set Filter Euler AdaptedRadius UniformAdaptedBounds
open scoped Topology

def pointEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ) (s : ℝ) : ℝ :=
  -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ε i * ε j * G0 (b i s - b j s)) -
    ∑ i, ε i * P (s, b i s)

def pointRate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (db : ι → Plane) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ε i * ε j * fderiv ℝ G0 (b i t - b j t) (db i - db j)) -
    ∑ i, ε i * fderiv ℝ P (t, b i t) (1, db i)

theorem hasDerivAt_pointEnergy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} {db : ι → Plane} {P : ℝ × Plane → ℝ} {t : ℝ}
    (hb : ∀ i, HasDerivAt (b i) (db i) t)
    (hsep : ∀ i j, i ≠ j → b i t ≠ b j t)
    (hP : ∀ i, DifferentiableAt ℝ P (t, b i t)) :
    HasDerivAt (pointEnergy ε b P) (pointRate ε b db P t) t := by
  have hG (i j : ι) (hij : i < j) :
      HasDerivAt (fun s => ε i * ε j * G0 (b i s - b j s))
        (ε i * ε j * fderiv ℝ G0 (b i t - b j t) (db i - db j)) t := by
    have hd : DifferentiableAt ℝ G0 (b i t - b j t) :=
      (contDiffAt_G0 (sub_ne_zero.mpr (hsep i j hij.ne))).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt t ((hb i).sub (hb j))).const_mul (ε i * ε j)
  have hI : HasDerivAt
      (fun s => ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ε i * ε j * G0 (b i s - b j s))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ε i * ε j * fderiv ℝ G0 (b i t - b j t) (db i - db j)) t :=
    HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      HasDerivAt.fun_sum (fun j hj => hG i j (Finset.mem_filter.mp hj).2))
  have hE := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    ((hP i).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hb i))).const_mul (ε i))
  exact hI.neg.sub hE

theorem pointRate_eq_kernel {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (db : ι → Plane) (P : ℝ × Plane → ℝ) (t : ℝ)
    (hsep : ∀ i j, i ≠ j → b i t ≠ b j t) :
    pointRate ε b db P t =
      -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ε i * ε j * kernelToDual (kernel (b i t - b j t)) (db i - db j)) -
      ∑ i, ε i * fderiv ℝ P (t, b i t) (1, db i) := by
  unfold pointRate
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  rw [fderiv_G0_eq_kernelToDual (sub_ne_zero.mpr (hsep i j (Finset.mem_filter.mp hj).2.ne))]

end EulerLean.Patch.PointEnergyDerivative
