import EulerLean.Patch.PointEnergyDerivative

/-!
# Actual point-energy rate in physical point velocities

Source: PDFp76 before (7.3). The actual kernel sum, the actual spatial
stream gradient, and genuine center/stream derivatives identify the raw
finite-pair derivative with the point-velocity pairing. Oddness of the
kernel proves the finite antisymmetric identity; no desired point-energy
rate or conservation law is a hypothesis. Strengths are arbitrary real
numbers and retain their labels throughout every sum.
-/

noncomputable section

namespace EulerLean.Patch.PointEnergyVelocity

open Set Filter Euler AdaptedRadius UniformAdaptedBounds PointEnergyDerivative
open scoped Topology

def pointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ) (t : ℝ) (i : ι) : Plane :=
  (∑ j ∈ Finset.univ.erase i, ε j • kernel (b i t - b j t)) +
    perp (gradient (fun x : Plane => P (t, x)) (b i t))

def velocityRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (db : ι → Plane) (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  (∑ i, ε i * inner ℝ (perp (pointVelocity ε b P t i)) (db i)) -
    ∑ i, ε i * fderiv ℝ P (t, b i t) (1, 0)

theorem kernelToDual_apply (w v : Plane) : kernelToDual w v = -inner ℝ (perp w) v := by
  have hs : quarterTurn.symm w = -perp w := by
    apply quarterTurn.injective
    rw [LinearIsometryEquiv.apply_symm_apply, quarterTurn_apply, perp_neg, perp_perp, neg_neg]
  change inner ℝ (quarterTurn.symm w) v = _
  rw [hs, inner_neg_left]

/-- An actual joint derivative gives the actual spatial slice derivative. -/
theorem hasFDerivAt_spatialSlice {P : ℝ × Plane → ℝ} {t : ℝ} {x : Plane}
    (hP : DifferentiableAt ℝ P (t, x)) :
    HasFDerivAt (fun y : Plane => P (t, y))
      ((fderiv ℝ P (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x := by
  have hp : HasFDerivAt (fun y : Plane => (t, y)) (ContinuousLinearMap.inr ℝ ℝ Plane) x := by
    convert! ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)) using 1
  exact hP.hasFDerivAt.comp x hp

theorem hasDerivAt_timeSlice {P : ℝ × Plane → ℝ} {t : ℝ} {x : Plane}
    (hP : DifferentiableAt ℝ P (t, x)) :
    HasDerivAt (fun s : ℝ => P (s, x)) (fderiv ℝ P (t, x) (1, 0)) t := by
  convert! hP.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) using 1

theorem full_fderiv_eq_time_add_space {P : ℝ × Plane → ℝ} {t : ℝ} {x : Plane}
    (hP : DifferentiableAt ℝ P (t, x)) (v : Plane) :
    fderiv ℝ P (t, x) (1, v) = fderiv ℝ P (t, x) (1, 0) +
      fderiv ℝ (fun y : Plane => P (t, y)) x v := by
  rw [(hasFDerivAt_spatialSlice hP).fderiv]
  change _ = fderiv ℝ P (t, x) (1, 0) + fderiv ℝ P (t, x) (0, v)
  rw [← map_add]
  congr 1
  simp

/-- True antisymmetric pair algebra: each unordered difference pairing
equals the full erased-diagonal row sum, with no factor two left over. -/
theorem sum_antisymmetric_pairings {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : ι → ι → Plane) (v : ι → Plane) (hB : ∀ i j, B j i = -B i j) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), inner ℝ (B i j) (v i - v j)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, inner ℝ (B i j) (v i) := by
  let f : ι → ι → ℝ := fun i j => inner ℝ (B i j) (v i - v j)
  let S : ℝ := ∑ i, ∑ j, inner ℝ (B i j) (v i)
  have hsym (i j : ι) : f i j = f j i := by
    simp only [f, hB i j, inner_neg_left, inner_sub_right]
    ring
  have hswap : (∑ i, ∑ j, inner ℝ (B i j) (v j)) = -S := by
    calc
      _ = ∑ j, ∑ i, inner ℝ (B i j) (v j) := Finset.sum_comm
      _ = ∑ i, ∑ j, -inner ℝ (B i j) (v i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB, inner_neg_left]
      _ = _ := by simp only [S, Finset.sum_neg_distrib]
  have hfull : (∑ i, ∑ j, f i j) = 2 * S := by
    simp only [f, inner_sub_right, Finset.sum_sub_distrib]
    rw [hswap]
    change S - -S = 2 * S
    ring
  have hs := ClusterEnergy.sum_symmetric f hsym
  have hd : (∑ i, f i i) = 0 := by simp only [f, sub_self, inner_zero_right, Finset.sum_const_zero]
  rw [hd, zero_add] at hs
  have hu : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) = S := by linarith
  refine hu.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hz : B i i = 0 := CharZero.eq_neg_self_iff.mp (hB i i)
  have he := Finset.sum_erase_add Finset.univ (fun j => inner ℝ (B i j) (v i)) (Finset.mem_univ i)
  rw [hz, inner_zero_left, add_zero] at he
  exact he.symm

theorem inner_perp_pointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (P : ℝ × Plane → ℝ) (t : ℝ) (i : ι) (v : Plane) :
    inner ℝ (perp (pointVelocity ε b P t i)) v =
      (∑ j ∈ Finset.univ.erase i, ε j * inner ℝ (perp (kernel (b i t - b j t))) v) -
        fderiv ℝ (fun x : Plane => P (t, x)) (b i t) v := by
  simp only [pointVelocity, perp_add, perp_sum, perp_smul, perp_perp,
    inner_add_left, sum_inner, real_inner_smul_left, inner_neg_left, inner_gradient_left,
    sub_eq_add_neg]

theorem pointRate_eq_velocityRate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (db : ι → Plane) (P : ℝ × Plane → ℝ) (t : ℝ)
    (hsep : ∀ i j, i ≠ j → b i t ≠ b j t)
    (hP : ∀ i, DifferentiableAt ℝ P (t, b i t)) :
    pointRate ε b db P t = velocityRate ε b db P t := by
  let B : ι → ι → Plane := fun i j => (ε i * ε j) • perp (kernel (b i t - b j t))
  have hB (i j : ι) : B j i = -B i j := by
    simp only [B, show b j t - b i t = -(b i t - b j t) by abel, kernel_neg, perp_neg, smul_neg]
    rw [mul_comm]
  have hp := sum_antisymmetric_pairings B db hB
  simp only [B, real_inner_smul_left] at hp
  have hraw : -(∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      ε i * ε j * kernelToDual (kernel (b i t - b j t)) (db i - db j)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ε i * ε j * inner ℝ (perp (kernel (b i t - b j t))) (db i - db j) := by
    simp only [kernelToDual_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hrow (i : ι) : (∑ j ∈ Finset.univ.erase i,
      ε i * ε j * inner ℝ (perp (kernel (b i t - b j t))) (db i)) =
      ε i * ∑ j ∈ Finset.univ.erase i, ε j * inner ℝ (perp (kernel (b i t - b j t))) (db i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hstream : (∑ i, ε i * fderiv ℝ P (t, b i t) (1, db i)) =
      (∑ i, ε i * fderiv ℝ P (t, b i t) (1, 0)) +
        ∑ i, ε i * fderiv ℝ (fun x : Plane => P (t, x)) (b i t) (db i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [full_fderiv_eq_time_add_space (hP i)]; ring
  rw [PointEnergyDerivative.pointRate_eq_kernel ε b db P t hsep, hraw, hp, hstream]
  unfold velocityRate
  simp_rw [hrow, inner_perp_pointVelocity, mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

theorem hasDerivAt_pointEnergy_velocityRate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} {db : ι → Plane} {P : ℝ × Plane → ℝ} {t : ℝ}
    (hb : ∀ i, HasDerivAt (b i) (db i) t)
    (hsep : ∀ i j, i ≠ j → b i t ≠ b j t)
    (hP : ∀ i, DifferentiableAt ℝ P (t, b i t)) :
    HasDerivAt (pointEnergy ε b P) (velocityRate ε b db P t) t := by
  have h := hasDerivAt_pointEnergy ε hb hsep hP
  rw [pointRate_eq_velocityRate ε b db P t hsep hP] at h
  exact h

/-- The actual center jet removes the point velocity's own perpendicular
pairing. Only the actual internal/exterior errors remain in the rate. -/
theorem hasDerivAt_pointEnergy_errors {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ε : ι → ℝ) {b : ι → ℝ → Plane} {db δint δext : ι → Plane} {P : ℝ × Plane → ℝ} {t : ℝ}
    (hb : ∀ i, HasDerivAt (b i) (db i) t)
    (hsep : ∀ i j, i ≠ j → b i t ≠ b j t)
    (hP : ∀ i, DifferentiableAt ℝ P (t, b i t))
    (hjet : ∀ i, db i = pointVelocity ε b P t i + δint i + δext i) :
    HasDerivAt (pointEnergy ε b P)
      ((∑ i, ε i * inner ℝ (perp (pointVelocity ε b P t i)) (δint i + δext i)) -
        ∑ i, ε i * fderiv ℝ P (t, b i t) (1, 0)) t := by
  have h := hasDerivAt_pointEnergy_velocityRate ε hb hsep hP
  have heq : velocityRate ε b db P t =
      (∑ i, ε i * inner ℝ (perp (pointVelocity ε b P t i)) (δint i + δext i)) -
        ∑ i, ε i * fderiv ℝ P (t, b i t) (1, 0) := by
    unfold velocityRate
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hz : inner ℝ (perp (pointVelocity ε b P t i)) (pointVelocity ε b P t i) = 0 := by
      rw [real_inner_comm]
      exact inner_self_perp _
    rw [hjet i, inner_add_right, inner_add_right, hz, zero_add, inner_add_right]
  rw [heq] at h
  exact h

end EulerLean.Patch.PointEnergyVelocity
