import EulerLean.Scales.ExteriorHierarchySums

/-!
# Coarse exterior Hessian mass sum at every index

Source: PDF page 30, the Hessian part of (4.1), used in the observer-speed
term of (4.3). The original Gaussian hierarchy gives the cubic mass sum
at most 4*h^beta*R_n^(nu-3), including the outermost observed index n=0.
There are all coarser sources and an arbitrary finite number of finer
sources; the constant is independent of that cutoff and the index.
This is scalar scale algebra, not a supplied field/PDE estimate. The
adjacent-radius improvement at n>=1 remains in ExteriorHierarchySums.
-/

noncomputable section
namespace EulerLean.Scales.ExteriorHierarchyCoarseSums

theorem hessian_mass_sum_le {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L) (n N:ℕ):
    (∑k∈Finset.range n,Gamma q L k/R L k^3)+
      (∑k∈Finset.range N,Gamma q L (n+1+k)/R L n^3)≤
      4*h L^beta q*R L n^(nu q-3):=by
  obtain ⟨hL0,hnu,hinv⟩:=ExteriorHierarchySums.decay_of_log_eight hq hL
  have hout:=ExteriorHierarchySums.outer_hessian_sum_le hq hL0 hinv n
  rw [Finset.sum_range_succ] at hout
  have hself:0≤Gamma q L n/R L n^3:=div_nonneg (Gamma_pos q L n).le (pow_pos (R_pos L n) 3).le
  have hi:=ExteriorHierarchySums.inner_mass_sum_le hq hL0 hnu n 3 N
  norm_num only [Nat.cast_ofNat] at hi
  have hratio:=ExteriorHierarchySums.radial_ratio_power_le_one hL0 (nu_pos hq).le n
  have hprod:R L n^(nu q-3)*radialRatio L n^nu q≤R L n^(nu q-3):=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio
      (Real.rpow_pos_of_pos (R_pos L n) _).le
  have hibound:=mul_le_mul_of_nonneg_left hprod
    (show 0≤2*h L^beta q from mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (h_pos L) _).le)
  have hi':(∑k∈Finset.range N,Gamma q L (n+1+k)/R L n^3)≤2*h L^beta q*R L n^(nu q-3):=
    hi.trans hibound
  linarith only [hout,hself,hi']

end EulerLean.Scales.ExteriorHierarchyCoarseSums
