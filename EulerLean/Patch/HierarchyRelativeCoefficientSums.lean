import EulerLean.Patch.HierarchyExteriorFiniteGradient

/-!
# Original-clock scalar coefficients for source (5.13)

Source PDF pp.47--48, the first-group coefficient sum and the index-n
translation/variance coefficients following (5.13). These use the literal
fixed hierarchy, original tau_n, and ell_kj=csep*max(R_k,R_j).

The already proved Gaussian mass sum supplies the lower-index bound;
no new summability or Gaussian estimate is assumed. The graph factor is
at most1/16 under honest4*a_j<=ell_kj. The index-n terms use the exact
original tau_n*Gamma_n=d_n^2, a_n=d_n*eta_n and ordered radii, including
all permitted boundary indices. The separation coefficient stays explicit.

These are scalar applications only. They do not bound actual graph norms
by a relative envelope, sum canonical field derivatives, prove the neutral
higher-index moment bound (5.14), establish any schedule/crossing, or
assert source (5.22). All four signed component sums remain separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyRelativeCoefficientSums
open Scales

private theorem graph_factor {a ell : ℝ} (ha : 0≤a) (hell : 0<ell) (hfar : 4*a≤ell) :
    (a/ell)^2≤(1/16:ℝ) := by
  have hh : a/ell≤1/4 := (div_le_iff₀ hell).mpr (by linarith only [hfar])
  have hpow:=pow_le_pow_left₀ (div_nonneg ha hell.le) hh 2
  norm_num only [div_pow,one_pow,show (4:ℝ)^2=16 by norm_num] at hpow
  simpa only [div_pow] using hpow

/-- The literal first-group sum of (5.13), with a fixed positive physical
separation coefficient and the original index-n clock. -/
theorem lower_index_sum {q L csep : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hsep : Real.log 2≤3*alpha q*L) (hc : 0<csep) {k n : ℕ} (hkn : k<n) :
    tau q L n*(∑j∈(Finset.range n).erase k,
      Gamma q L j/(csep*max (R L k) (R L j))^2)≤
      (4/csep^2)*tau q L n*h L^beta q := by
  have hk : k≤n-1 := by omega
  have hn : n-1+1=n := by omega
  have hMass:=HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hsep hk
  rw [hn] at hMass
  have hEq : (∑j∈(Finset.range n).erase k,
      Gamma q L j/(csep*max (R L k) (R L j))^2)=
      (1/csep^2)*(∑j∈(Finset.range n).erase k,Gamma q L j/(max (R L k) (R L j))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  rw [hEq]
  have hh:=mul_le_mul_of_nonneg_left hMass
    (mul_nonneg (tau_pos q L n).le (one_div_nonneg.mpr (pow_pos hc 2).le))
  convert! hh using 1 <;> ring

/-- The SAME scalar weights with the genuine patch-radius square factor.
The graph differences themselves are retained for a later relative estimate. -/
theorem lower_index_graph_sum {q L csep : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hsep : Real.log 2≤3*alpha q*L) (hc : 0<csep) {k n : ℕ} (hkn : k<n)
    (hfar : ∀j∈(Finset.range n).erase k,4*a q L j≤csep*max (R L k) (R L j)) :
    tau q L n*(∑j∈(Finset.range n).erase k,
      (Gamma q L j/(csep*max (R L k) (R L j))^2)*
        (a q L j/(csep*max (R L k) (R L j)))^2)≤
      (1/16:ℝ)*((4/csep^2)*tau q L n*h L^beta q) := by
  have hTerm (j : ℕ) (hj : j∈(Finset.range n).erase k) :
      (Gamma q L j/(csep*max (R L k) (R L j))^2)*
        (a q L j/(csep*max (R L k) (R L j)))^2≤
      (Gamma q L j/(csep*max (R L k) (R L j))^2)*(1/16:ℝ) := by
    apply mul_le_mul_of_nonneg_left
      (graph_factor (a_pos q L j).le
        (mul_pos hc ((R_pos L k).trans_le (le_max_left _ _))) (hfar j hj))
    exact div_nonneg (Gamma_pos q L j).le (sq_nonneg _)
  have hSum:=Finset.sum_le_sum hTerm
  have hh:=mul_le_mul_of_nonneg_left hSum (tau_pos q L n).le
  rw [←Finset.sum_mul] at hh
  have hBase:=mul_le_mul_of_nonneg_left (lower_index_sum hq hL hsep hc hkn)
    (show (0:ℝ)≤1/16 by norm_num)
  exact hh.trans (by convert! hBase using 1; ring)

/-- Exact clock cancellation bounds the index-n displacement coefficient
by the original positionRatio_n cubed. No assumption on q is needed here. -/
theorem nth_translation {q L csep : ℝ} (hL : Real.log 8≤L)
    (hc : 0<csep) {k n : ℕ} (hkn : k<n) :
    tau q L n*Gamma q L n*d q L n/(csep*R L k)^3≤
      positionRatio q L n^3/csep^3 := by
  have hR : R L n≤R L k := StoppedHierarchySeparation.radius_antitone
    (L_pos_of_log_eight_le hL).le (Nat.le_of_lt hkn)
  have hRatio : d q L n/R L k≤positionRatio q L n :=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR
  have hEq : tau q L n*Gamma q L n*d q L n/(csep*R L k)^3=
      (d q L n/R L k)^3/csep^3 := by
    dsimp only [tau]
    field_simp [(Gamma_pos q L n).ne',(R_pos L k).ne',hc.ne']
  rw [hEq]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (d_pos q L n).le (R_pos L k).le) hRatio 3) (pow_pos hc 3).le

/-- The index-n variance coefficient is bounded by the original eta_n^2,
with the fourth power of the fixed separation coefficient retained. -/
theorem nth_variance {q L csep : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hc : 0<csep) {k n : ℕ} (hkn : k<n) :
    tau q L n*Gamma q L n*(a q L n)^2/(csep*R L k)^4≤
      (eta q L n)^2/csep^4 := by
  have hR : R L n≤R L k := StoppedHierarchySeparation.radius_antitone
    (L_pos_of_log_eight_le hL).le (Nat.le_of_lt hkn)
  have hRatio : d q L n/R L k≤positionRatio q L n :=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR
  have hOne : d q L n/R L k≤1 := hRatio.trans
    ((positionRatio_le_one_eighth hq hL n).trans (by norm_num))
  have hPower : (d q L n/R L k)^4≤1 :=
    (pow_le_pow_left₀ (div_nonneg (d_pos q L n).le (R_pos L k).le) hOne 4).trans_eq (one_pow 4)
  have hEq : tau q L n*Gamma q L n*(a q L n)^2/(csep*R L k)^4=
      ((d q L n/R L k)^4*(eta q L n)^2)/csep^4 := by
    dsimp only [tau,a]
    field_simp [(Gamma_pos q L n).ne',(R_pos L k).ne',hc.ne']
  rw [hEq]
  apply div_le_div_of_nonneg_right _ (pow_pos hc 4).le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hPower (sq_nonneg (eta q L n))

end EulerLean.Patch.HierarchyRelativeCoefficientSums
