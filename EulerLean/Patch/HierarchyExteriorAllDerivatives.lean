import EulerLean.Patch.SeparatedCanonicalAllDerivatives
import EulerLean.Patch.HierarchyConfigurationSpeed
import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Scales.ExteriorClockCosts

/-!
# Every real spatial derivative of the actual remote hierarchy field

Source: PDF page 32, the remote SPATIAL part of (4.5). Actual current
probability carriers give the positive max-radius source gaps. Absolute
canonical Cauchy bounds establish each component's genuine smoothness;
primary finite-sum and constant-scalar calculus identify ALL real iterated
derivatives of the original finite signed field. Only afterward are the
four component norms and original gradient mass sum estimated.

The constant 64 and analytic allowance 8 precede every derivative order,
index, cutoff, current density, observer and translation. Original scale
identities give the stated physical tau normalization. This is a spatial
remote-field consumer: same-index companions, actual centroid/material
derivatives and joint spacetime regularity remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorAllDerivatives
open Set MeasureTheory Euler

private theorem cauchy_gap_bound {d e : ℝ} (hd : 0 < d) (hde : d ≤ e)
    (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * (2/(e/2)) / ((e/2)/4)^n ≤
      (4*8^n*(n.factorial : ℝ)) / (e^2*d^(n-1)) := by
  have he : 0 < e := hd.trans_le hde
  have hpow : e^2*d^(n-1) ≤ e^(n+1) := by
    calc
      _ ≤ e^2*e^(n-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hde _) (sq_nonneg e)
      _ = e^(n+1) := by rw [←pow_add]; congr 1; omega
  have hEq : (n.factorial : ℝ) * (2/(e/2)) / ((e/2)/4)^n =
      (4*8^n*(n.factorial : ℝ)) / e^(n+1) := by
    rw [show (e/2)/4=e/8 by ring,div_pow,pow_succ]
    field_simp
    ring
  rw [hEq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

theorem all_orders {q L δ : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j| = 1)
    (μ : ℕ → Fin 4 → Plane → ℝ) (Z x : Plane)
    (hμ : ∀ k ≤ N, ∀ j, Integrable (μ k j) volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ k j y) = 1)
    (hcarrier : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j y = 0)
    (hx : x ∈ Metric.closedBall (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (v : ℕ) (hv : 1 ≤ v) :
    (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
      Integrable (fun y : Plane => μ k j y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => μ k j y • fderiv ℝ kernel (x-y)) volume) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (HierarchyExteriorFiniteGradient.field q L N n ε μ) x ∧
      iteratedFDeriv ℝ v (HierarchyExteriorFiniteGradient.field q L N n ε μ) x =
        ∑ k ∈ (Finset.range (N+1)).erase n, ∑ j : Fin 4,
          (Scales.Gamma q L k*ε j) • iteratedFDeriv ℝ v (canonicalVelocity (μ k j)) x ∧
      ‖iteratedFDeriv ℝ v (HierarchyExteriorFiniteGradient.field q L N n ε μ) x‖ ≤
        64*8^v*(v.factorial : ℝ)*Scales.h L^Scales.beta q / (Scales.d q L n)^(v-1) ∧
      ‖iteratedFDeriv ℝ v (HierarchyExteriorFiniteGradient.field q L N n ε μ) x‖ ≤
        64*8^v*(v.factorial : ℝ) / (Scales.tau q L n*(Scales.d q L n)^(v-1)) := by
  let s : Finset ℕ := (Finset.range (N+1)).erase n
  let e (k : ℕ) := max (Scales.R L n) (Scales.R L k)
  let d := Scales.d q L n
  have hd : 0 < d := Scales.d_pos q L n
  have hL0 : 0 ≤ L := (Scales.L_pos_of_log_eight_le hL).le
  have hde (k : ℕ) : d ≤ e k :=
    (HierarchyConfigurationSpeed.d_le_radius hq hL0 n).trans (le_max_left _ _)
  have hkN (k : ℕ) (hk : k ∈ s) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hSource (k : ℕ) (hk : k ∈ s) (j : Fin 4) :=
    SeparatedCanonicalAllDerivatives.all_orders (hμ k (hkN k hk) j) (hpos k (hkN k hk) j)
      (hmass k (hkN k hk) j) (half_pos (hd.trans_le (hde k)))
      (StoppedHierarchySeparation.active_source_gap hL hδ hδmax
        (Finset.mem_erase.mp hk).1.symm Z x hx (hcarrier k (hkN k hk) j)) v
  have hCv (k : ℕ) (hk : k ∈ s) (j : Fin 4) : ContDiffAt ℝ v (canonicalVelocity (μ k j)) x :=
    (hSource k hk j).2.2.1.of_le (by exact_mod_cast (show (v : ℕ∞) ≤ ⊤ from le_top))
  have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (HierarchyExteriorFiniteGradient.field q L N n ε μ) x :=
    ContDiffAt.sum (fun k hk => ContDiffAt.sum (fun j (_ : j ∈ Finset.univ) =>
      (hSource k hk j).2.2.1.const_smul (Scales.Gamma q L k*ε j)))
  have hSumCv (k : ℕ) (hk : k ∈ s) :
      ContDiffAt ℝ v (fun z => ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) z) x :=
    ContDiffAt.sum (fun j (_ : j ∈ Finset.univ) => (hCv k hk j).const_smul _)
  have hDeriv : iteratedFDeriv ℝ v (HierarchyExteriorFiniteGradient.field q L N n ε μ) x =
      ∑ k ∈ s, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) •
        iteratedFDeriv ℝ v (canonicalVelocity (μ k j)) x := by
    change iteratedFDeriv ℝ v (fun z => ∑ k ∈ s, ∑ j : Fin 4,
      (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) z) x = _
    rw [iteratedFDeriv_fun_sum_apply hSumCv]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedFDeriv_fun_sum_apply (fun j (_ : j ∈ Finset.univ) => (hCv k hk j).const_smul (Scales.Gamma q L k*ε j))]
    exact Finset.sum_congr rfl (fun j _ => iteratedFDeriv_const_smul_apply' (hCv k hk j))
  let A : ℝ := 4*8^v*(v.factorial : ℝ)/d^(v-1)
  have hA : 0 ≤ A := by positivity
  let V (k : ℕ) (j : Fin 4) := (Scales.Gamma q L k*ε j) •
    iteratedFDeriv ℝ v (canonicalVelocity (μ k j)) x
  have hV (k : ℕ) (hk : k ∈ s) (j : Fin 4) : ‖V k j‖ ≤ A*(Scales.Gamma q L k/(e k)^2) := by
    have hb := (hSource k hk j).2.2.2.trans (cauchy_gap_bound hd (hde k) v hv)
    dsimp only [V]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε j,mul_one]
    exact (mul_le_mul_of_nonneg_left hb (Scales.Gamma_pos q L k).le).trans_eq (by dsimp only [A]; ring)
  have hRaw : ‖iteratedFDeriv ℝ v (HierarchyExteriorFiniteGradient.field q L N n ε μ) x‖ ≤
      64*8^v*(v.factorial : ℝ)*Scales.h L^Scales.beta q/d^(v-1) := by
    rw [hDeriv]
    calc
      _ ≤ 4*∑ k ∈ s, A*(Scales.Gamma q L k/(e k)^2) :=
        HierarchyExteriorHessian.norm_four_sum_le s V _ hV
      _ = (4*A)*(∑ k ∈ s,Scales.Gamma q L k/(e k)^2) := by rw [←Finset.mul_sum]; ring
      _ ≤ (4*A)*(4*Scales.h L^Scales.beta q) := mul_le_mul_of_nonneg_left
        (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hsep hnN) (by positivity)
      _ = _ := by dsimp only [A]; ring
  have hClock : Scales.tau q L n*Scales.h L^Scales.beta q ≤ 1 := by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq]
    have hh : Scales.h L^(2 : ℝ) ≤ 1 := by
      rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
      linarith only [hL0]
    exact (mul_le_mul hh (Scales.ExteriorHierarchySums.radius_power_le_one hL0 (Scales.alpha_pos hq).le n)
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le zero_le_one).trans_eq (one_mul 1)
  have hH : Scales.h L^Scales.beta q ≤ 1/Scales.tau q L n :=
    (le_div_iff₀ (Scales.tau_pos q L n)).mpr (by simpa only [mul_comm] using hClock)
  refine ⟨fun k hk j => ⟨(hSource k hk j).1,(hSource k hk j).2.1⟩,hSmooth,hDeriv,hRaw,?_⟩
  apply hRaw.trans
  calc
    _ ≤ 64*8^v*(v.factorial : ℝ)*(1/Scales.tau q L n)/d^(v-1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by positivity)) (by positivity)
    _ = _ := by dsimp only [d]; ring

end EulerLean.Patch.HierarchyExteriorAllDerivatives
