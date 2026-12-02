import EulerLean.Patch.HierarchyRelativeCoefficientSums

/-!
# Original-clock cubic coefficients for observing-shape restoration

Source printed51. The actual hierarchy ratio d_k/R_k<=1/8 and the
literal ell_kj=max(R_k,R_j)/2 reduce the cubic observer weight to1/32
of the existing quadratic coefficient. The already proved Gaussian sum
then gives one uniform bound on the ORIGINAL tau_n clock. No graph norm,
relative envelope, field estimate or new choice of L is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyObserverCoefficientSums
open Scales

theorem lower_index_cubic_sum {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*alpha q*L) {k n:ℕ} (hkn:k<n):
    tau q L n*(d q L k)^2/R L k *
      (∑j∈(Finset.range n).erase k,Gamma q L j/(max (R L k) (R L j)/2)^3)≤
      (1/2:ℝ)*tau q L n*h L^beta q:=by
  let s:Finset ℕ:=(Finset.range n).erase k
  let ell:=fun j=>max (R L k) (R L j)/2
  have hR:0<R L k:=R_pos L k
  have hRadius:d q L k≤R L k/8:=by
    have hh:=positionRatio_le_one_eighth hq hL k
    change d q L k/R L k≤1/8 at hh
    exact ((div_le_iff₀ hR).mp hh).trans_eq (by ring)
  have hSquare:(d q L k)^2≤(R L k)^2/64:=
    (pow_le_pow_left₀ (d_pos q L k).le hRadius 2).trans_eq (by ring)
  have hTerm (j:ℕ):
      ((d q L k)^2/R L k)*(Gamma q L j/(ell j)^3)≤
        (1/32:ℝ)*(Gamma q L j/(ell j)^2):=by
    have hEll:0<ell j:=half_pos (hR.trans_le (le_max_left _ _))
    have hHalf:R L k/2≤ell j:=
      div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    have hProduct:(d q L k)^2≤(R L k*ell j)/32:=by
      calc
        _≤(R L k)^2/64:=hSquare
        _=R L k*(R L k/2)/32:=by ring
        _≤(R L k*ell j)/32:=div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHalf hR.le) (by norm_num)
    have hRatio:(d q L k)^2/(R L k*ell j)≤1/32:=by
      apply (div_le_iff₀ (mul_pos hR hEll)).mpr
      exact hProduct.trans_eq (by ring)
    calc
      _=((d q L k)^2/(R L k*ell j))*(Gamma q L j/(ell j)^2):=by
        field_simp [hR.ne',hEll.ne']
      _≤(1/32:ℝ)*(Gamma q L j/(ell j)^2):=mul_le_mul_of_nonneg_right
        hRatio (div_nonneg (Gamma_pos q L j).le (sq_nonneg _))
  have hBase:=HierarchyRelativeCoefficientSums.lower_index_sum hq hL hScale
    (by norm_num : (0:ℝ)<1/2) hkn
  have hDenom (j:ℕ):(1/2:ℝ)*max (R L k) (R L j)=ell j:=by
    dsimp only [ell]
    ring
  simp only [hDenom,show (4:ℝ)/(1/2)^2=16 by norm_num] at hBase
  change tau q L n*(∑j∈s,Gamma q L j/(ell j)^2)≤16*tau q L n*h L^beta q at hBase
  calc
    _=tau q L n*(∑j∈s,((d q L k)^2/R L k)*(Gamma q L j/(ell j)^3)):=by
      rw [←Finset.mul_sum]
      ring
    _≤tau q L n*(∑j∈s,(1/32:ℝ)*(Gamma q L j/(ell j)^2)):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>hTerm j) (tau_pos q L n).le
    _=(1/32:ℝ)*(tau q L n*(∑j∈s,Gamma q L j/(ell j)^2)):=by
      rw [←Finset.mul_sum]
      ring
    _≤(1/32:ℝ)*(16*tau q L n*h L^beta q):=
      mul_le_mul_of_nonneg_left hBase (by norm_num)
    _=_:=by ring

end EulerLean.Patch.HierarchyObserverCoefficientSums
