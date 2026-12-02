/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Imported.LeanPDE.DoubleRieszWeakPoisson
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Actual L2 pressure and its tested Poisson equation for an L4 plane field

The velocity is genuinely L4 before any product class or pressure class is
constructed. Coordinate products are genuinely L2 by Hölder, and the pressure
is the real part of the actual sum of the proved double-Riesz L2 operators.
There is no fallback class for nonintegrable products.

The elementary product, norm and finite-sum weak-Poisson arguments adapt
the read-only LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`:
* `PDE/Analysis/MeasureTheory/Lp/EuclideanFields.lean`, original SHA256
  `80ba9ccefecaebe0b57d41c08bba249dea31db5f95def2ac996f4d89729047b6`;
* `PDE/Fluid/NavierStokes/RieszPressure.lean`, original SHA256
  `56b17d2ef27b542a632ccfabec06616db85cebebd6ab662f2299097aead4cc56`;
* `PDE/Fluid/NavierStokes/RieszPressure/Sobolev.lean`, original SHA256
  `12d8826b305dfbf52eebf5b8a68c2b4c1c141a1aaf3fa90d33a6aa248628629d`.
The Apache header is retained; full license is in
`LICENSES/LeanPDE-Apache-2.0.txt`. The original unconditional product fallback
and continuous-representative selection are omitted. The domain is the real
Euclidean plane, definitions require the actual L4 proof, and both tested
integrabilities are explicitly derived. Imports use only the audited L2
multiplier/weak-Poisson leaf ports and primary mathlib Hölder theory.

This proves only an L2 pressure with its spatial weak-Poisson equation.
It does not prove the source L3 pressure bound, a general-q singular-integral
bound, or any momentum equation.
-/

noncomputable section

namespace EulerLean.Euler.L2PressurePoisson

open MeasureTheory PDE.Analysis.Fourier
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 2)

theorem memLp_component {u : Space → Space} (hu : MemLp u 4 volume) (i : Fin 2) :
    MemLp (fun x => u x i) 4 volume :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' hu

theorem memLp_product {u : Space → Space} (hu : MemLp u 4 volume) (i j : Fin 2) :
    MemLp (fun x => u x i * u x j) 2 volume := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  exact (memLp_component hu j).mul' (r := 2) (memLp_component hu i)

/-- A genuine product L2 class, constructed only from an actual L4 velocity. -/
def productL2 {u : Space → Space} (hu : MemLp u 4 volume) (i j : Fin 2) :
    Lp ℂ 2 (volume : Measure Space) :=
  (memLp_product hu i j).ofReal.toLp (fun x => ((u x i * u x j : ℝ) : ℂ))

theorem coeFn_productL2 {u : Space → Space} (hu : MemLp u 4 volume) (i j : Fin 2) :
    (productL2 hu i j : Space → ℂ) =ᵐ[volume] fun x => ((u x i * u x j : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

def complexPressure {u : Space → Space} (hu : MemLp u 4 volume) :
    Lp ℂ 2 (volume : Measure Space) :=
  ∑ i : Fin 2, ∑ j : Fin 2, doubleRiesz i j (productL2 hu i j)

/-- A real-valued representative of the actual Riesz pressure. -/
def pressure {u : Space → Space} (hu : MemLp u 4 volume) (x : Space) : ℝ :=
  (complexPressure hu x).re

theorem memLp_pressure {u : Space → Space} (hu : MemLp u 4 volume) :
    MemLp (pressure hu) 2 volume :=
  (Lp.memLp (complexPressure hu)).re

/-- The real L2 class is constructed from the proved real L2 representative. -/
def pressureL2 {u : Space → Space} (hu : MemLp u 4 volume) : Lp ℝ 2 (volume : Measure Space) :=
  (memLp_pressure hu).toLp (pressure hu)

theorem coeFn_pressureL2 {u : Space → Space} (hu : MemLp u 4 volume) :
    (pressureL2 hu : Space → ℝ) =ᵐ[volume] pressure hu :=
  MemLp.coeFn_toLp _

theorem pressure_ae_sum {u : Space → Space} (hu : MemLp u 4 volume) :
    pressure hu =ᵐ[volume]
      fun x => ∑ i : Fin 2, ∑ j : Fin 2, (doubleRiesz i j (productL2 hu i j) x).re := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin 2 => ∑ j : Fin 2, doubleRiesz i j (productL2 hu i j)),
    ae_all_iff.2 fun i : Fin 2 => Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin 2 => doubleRiesz i j (productL2 hu i j))] with x hi hj
  unfold pressure complexPressure
  rw [hi, Finset.sum_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hj i, Finset.sum_apply, Complex.re_sum]

/-- The true product norm is bounded using Hölder before taking finite
real values of any extended norm. -/
theorem norm_productL2_le {u : Space → Space} (hu : MemLp u 4 volume) (i j : Fin 2) :
    ‖productL2 hu i j‖ ≤ (eLpNorm u 4 volume).toReal ^ 2 := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hi := memLp_component hu i
  have hj := memLp_component hu j
  have hcomp (k : Fin 2) : eLpNorm (fun x => u x k) 4 volume ≤ eLpNorm u 4 volume :=
    eLpNorm_mono fun x => PiLp.norm_apply_le _ k
  have hn : ‖productL2 hu i j‖ = (eLpNorm (fun x => u x i * u x j) 2 volume).toReal := by
    rw [productL2, Lp.norm_toLp]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => Complex.norm_real _)
  have hH : eLpNorm (fun x => u x i * u x j) 2 volume ≤
      eLpNorm (fun x => u x i) 4 volume * eLpNorm (fun x => u x j) 4 volume := by
    have hnorm := eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (p := 4) (q := 4) (r := 2)
      (f := fun x => u x j) (φ := fun x => u x i)
      hj.aestronglyMeasurable hi.aestronglyMeasurable
    convert! hnorm using 1
  rw [hn, sq]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hi.eLpNorm_ne_top hj.eLpNorm_ne_top) hH).trans ?_
  rw [ENNReal.toReal_mul]
  exact mul_le_mul (ENNReal.toReal_mono hu.eLpNorm_ne_top (hcomp i))
    (ENNReal.toReal_mono hu.eLpNorm_ne_top (hcomp j)) ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem norm_complexPressure_le {u : Space → Space} (hu : MemLp u 4 volume) :
    ‖complexPressure hu‖ ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 := by
  calc
    ‖complexPressure hu‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖productL2 hu i j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        norm_doubleRiesz_apply_le i j _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (eLpNorm u 4 volume).toReal ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_productL2_le hu i j
    _ = _ := by simp; ring

/-- The real pressure norm is finite first, and is bounded by four times
the square of the true L4 velocity norm. -/
theorem norm_pressure_le {u : Space → Space} (hu : MemLp u 4 volume) :
    (eLpNorm (pressure hu) 2 volume).toReal ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 := by
  apply le_trans (b := ‖complexPressure hu‖) _ (norm_complexPressure_le hu)
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono fun x => Complex.abs_re_le_norm _)

theorem norm_pressureL2_le {u : Space → Space} (hu : MemLp u 4 volume) :
    ‖pressureL2 hu‖ ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 := by
  simpa only [pressureL2, Lp.norm_toLp] using norm_pressure_le hu

theorem integrable_pressure_mul_laplacian {u : Space → Space} (hu : MemLp u 4 volume)
    {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun x => pressure hu x * PDE.laplacian χ x) volume :=
  integrable_re_mul_laplacian (complexPressure hu) hχ hc

theorem integrable_product_mul_secondDeriv {u : Space → Space} (hu : MemLp u 4 volume)
    {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (i j : Fin 2) :
    Integrable (fun x => u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) volume :=
  (memLp_product hu i j).integrable_mul (q := 2)
    ((PDE.contDiff_top_iteratedPartialDeriv hχ [i, j]).continuous.memLp_of_hasCompactSupport
      (hc.iteratedPartialDeriv [i, j]))

theorem integrable_quadratic_test {u : Space → Space} (hu : MemLp u 4 volume)
    {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
      u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) volume :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_product_mul_secondDeriv hu hχ hc i j

/-- The actual tested Poisson equation. Both densities are integrable
before finite-sum Bochner integral linearity is applied. -/
theorem weak_poisson {u : Space → Space} (hu : MemLp u 4 volume)
    {χ : Space → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun x => pressure hu x * PDE.laplacian χ x) volume ∧
      Integrable (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
        u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) volume ∧
      (∫ x, pressure hu x * PDE.laplacian χ x) =
        -(∫ x, ∑ i : Fin 2, ∑ j : Fin 2, u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) := by
  have hint (i j : Fin 2) : Integrable
      (fun x => (doubleRiesz i j (productL2 hu i j) x).re * PDE.laplacian χ x) volume :=
    integrable_re_mul_laplacian _ hχ hc
  have hterm (i j : Fin 2) :
      (∫ x, (doubleRiesz i j (productL2 hu i j) x).re * PDE.laplacian χ x) =
        -(∫ x, u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) := by
    rw [integral_re_doubleRiesz_mul_laplacian i j _ hχ hc]
    congr 1
    apply integral_congr_ae
    filter_upwards [coeFn_productL2 hu i j] with x hx
    rw [hx, Complex.ofReal_re]
  have hsum : (fun x => pressure hu x * PDE.laplacian χ x) =ᵐ[volume]
      fun x => ∑ i : Fin 2, ∑ j : Fin 2,
        (doubleRiesz i j (productL2 hu i j) x).re * PDE.laplacian χ x := by
    filter_upwards [pressure_ae_sum hu] with x hx
    rw [hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  refine ⟨integrable_pressure_mul_laplacian hu hχ hc, integrable_quadratic_test hu hχ hc, ?_⟩
  rw [integral_congr_ae hsum,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hterm]
  simp_rw [Finset.sum_neg_distrib]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_product_mul_secondDeriv hu hχ hc i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => integrable_product_mul_secondDeriv hu hχ hc i j]

/-- A genuine real L2 pressure exists for every actual L4 vector field,
with the finite norm bound and the tested spatial Poisson equation. -/
theorem exists_pressure {u : Space → Space} (hu : MemLp u 4 volume) :
    ∃ P : Space → ℝ, MemLp P 2 volume ∧
      (eLpNorm P 2 volume).toReal ≤ 4 * (eLpNorm u 4 volume).toReal ^ 2 ∧
      ∀ χ : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        Integrable (fun x => P x * PDE.laplacian χ x) volume ∧
        Integrable (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
          u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) volume ∧
        (∫ x, P x * PDE.laplacian χ x) =
          -(∫ x, ∑ i : Fin 2, ∑ j : Fin 2, u x i * u x j * PDE.iteratedPartialDeriv [i, j] χ x) :=
  ⟨pressure hu, memLp_pressure hu, norm_pressure_le hu, fun _ hχ hc => weak_poisson hu hχ hc⟩

end EulerLean.Euler.L2PressurePoisson
