import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Scales.ExteriorHierarchyCoarseSums

/-!
# The actual hierarchy sum in the material-gradient exterior estimate

Source: PDF pages 30--32, the numerical second inequality of (4.3).
The physical source speed is the ORIGINAL Gamma_k/d_k. Positive-power
Gaussian sums control the self, source-speed and shear contributions;
the all-index coarse cubic sum controls the observed speed contribution.
The exact exponents are respectively 6*alpha, 4*alpha and 3*alpha.

The final finite sum, with ell_nk=max(R_n,R_k), is at most
16*h^(2*beta-1), uniformly in the cutoff, index and L under the original
scale margins. Each speed, circulation and radius remains its literal
hierarchy definition. The one scale choice precedes every cutoff.

This is proved scalar scale algebra. It is NOT a material derivative,
transport identity, common-bootstrap producer or joint smoothness claim.
Those analytic ingredients must establish the first inequality in (4.3)
before this numerical bound can be applied to an actual exterior field.
-/

noncomputable section
namespace EulerLean.Patch.MaterialExteriorHierarchySums
open Scales

def sourceSpeed (q L:ℝ) (n:ℕ):ℝ:=Gamma q L n/d q L n

theorem weighted_max_sum_eq {L:ℝ} (hL:0≤L) (w:ℕ→ℝ) {n N:ℕ} (hnN:n≤N) (p:ℕ):
    (∑k∈(Finset.range (N+1)).erase n,w k/(max (R L n) (R L k))^p)=
      (∑k∈Finset.range n,w k/R L k^p)+
      (∑k∈Finset.range (N-n),w (n+1+k)/R L n^p):=by
  let f:ℕ→ℝ:=fun k=>w k/(max (R L n) (R L k))^p
  have hanti:=StoppedHierarchySeparation.radius_antitone hL
  have hs:=Finset.sum_range_add f (n+1) (N-n)
  have he:=Finset.sum_erase_add (Finset.range (N+1)) f
    (show n∈Finset.range (N+1) by simpa only [Finset.mem_range] using Nat.lt_succ_of_le hnN)
  rw [show n+1+(N-n)=N+1 by omega] at hs
  rw [Finset.sum_range_succ f n] at hs
  have hsplit:(∑k∈(Finset.range (N+1)).erase n,f k)=
      (∑k∈Finset.range n,f k)+(∑k∈Finset.range (N-n),f (n+1+k)):=by linarith only [hs,he]
  change (∑k∈(Finset.range (N+1)).erase n,f k)=_
  rw [hsplit]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f]
    rw [max_eq_right (hanti (Nat.le_of_lt (Finset.mem_range.mp hk)))]
  · apply Finset.sum_congr rfl
    intro k _
    dsimp only [f]
    rw [max_eq_left (hanti (show n≤n+1+k by omega))]

theorem positive_power_max_sum_le {L r:ℝ} (hL:0≤L) (p:ℕ) (hr:(p:ℝ)<r)
    (hdecay:Real.log 2≤L*(r-(p:ℝ))) {n N:ℕ} (hnN:n≤N):
    (∑k∈(Finset.range (N+1)).erase n,R L k^r/(max (R L n) (R L k))^p)≤4:=by
  have hr0:0<r:=lt_of_le_of_lt (Nat.cast_nonneg p) hr
  have hrp:0<r-(p:ℝ):=sub_pos.mpr hr
  have hdecayr:Real.log 2≤L*r:=hdecay.trans (by nlinarith [mul_nonneg hL (Nat.cast_nonneg p)])
  rw [weighted_max_sum_eq hL _ hnN]
  have hout:(∑k∈Finset.range n,R L k^r/R L k^p)≤2:=by
    have hh:=ExteriorHierarchySums.radius_power_sum_le hL hrp hdecay 0 n
    have hR0:R L 0^(r-(p:ℝ))=1:=by simp [R]
    simp only [Nat.zero_add,hR0,mul_one] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.rpow_sub (R_pos L k),Real.rpow_natCast]
  have hin:(∑k∈Finset.range (N-n),R L (n+1+k)^r/R L n^p)≤2:=by
    have hh:=ExteriorHierarchySums.radius_power_sum_le hL hr0 hdecayr (n+1) (N-n)
    have hR:R L (n+1)^r≤R L n^r:=Real.rpow_le_rpow (R_pos L (n+1)).le
      (StoppedHierarchySeparation.radius_antitone hL (Nat.le_succ n)) hr0.le
    have hb:∑k∈Finset.range (N-n),R L (n+1+k)^r≤2*R L n^r:=
      hh.trans (mul_le_mul_of_nonneg_left hR (by norm_num))
    rw [←Finset.sum_div]
    calc
      _ ≤ (2*R L n^r)/R L n^p:=div_le_div_of_nonneg_right hb (pow_pos (R_pos L n) p).le
      _ = 2*R L n^(r-(p:ℝ)):=by rw [Real.rpow_sub (R_pos L n),Real.rpow_natCast];ring
      _ ≤ 2*1:=mul_le_mul_of_nonneg_left (ExteriorHierarchySums.radius_power_le_one hL hrp.le n) (by norm_num)
      _ = 2:=by ring
  linarith only [hout,hin]

theorem sourceSpeed_eq {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    sourceSpeed q L n=h L^(beta q-1)*R L n^(1+alpha q):=by
  have hnr:nu q-rho q=1+alpha q:=by
    rw [nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
    ring
  rw [sourceSpeed,Gamma_eq_exp,d_eq_exp,←Real.exp_sub,h,←Real.exp_mul,
    ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_add]
  congr 1
  have hn:nu q=1+alpha q+rho q:=by linarith
  rw [hn]
  ring


theorem Gamma_squared_eq (q L:ℝ) (n:ℕ):
    Gamma q L n^2=h L^(2*beta q)*R L n^(2*nu q):=by
  rw [Gamma_eq_exp,←Real.exp_nat_mul]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  norm_num
  ring

theorem Gamma_speed_eq {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    Gamma q L n*sourceSpeed q L n=h L^(2*beta q-1)*R L n^(nu q+1+alpha q):=by
  rw [Gamma_eq_exp,sourceSpeed_eq hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  ring

theorem observer_speed_eq {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    sourceSpeed q L n*(h L^beta q*R L n^(nu q-3))=
      h L^(2*beta q-1)*R L n^(4*alpha q):=by
  rw [sourceSpeed_eq hq,nu_eq_two_add_three_alpha hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  ring

theorem prefactor_le {q L:ℝ} (hL:0≤L):h L^(2*beta q)≤h L^(2*beta q-1):=by
  have hh:h L≤1:=by rw [h,Real.exp_le_one_iff];linarith
  have he:h L^(2*beta q)=h L^(2*beta q-1)*h L:=by
    calc
      _ = h L^((2*beta q-1)+1):=by congr 1;ring
      _ = _:=by rw [Real.rpow_add (h_pos L),Real.rpow_one]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos (h_pos L) _).le).trans_eq (mul_one _)


theorem prefactored_power_max_sum_le {L r c:ℝ} (hL:0≤L) (p:ℕ) (hr:(p:ℝ)<r)
    (hdecay:Real.log 2≤L*(r-(p:ℝ))) (hc:0≤c) {n N:ℕ} (hnN:n≤N):
    (∑k∈(Finset.range (N+1)).erase n,(c*R L k^r)/(max (R L n) (R L k))^p)≤4*c:=by
  calc
    _ = c*∑k∈(Finset.range (N+1)).erase n,R L k^r/(max (R L n) (R L k))^p:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ c*4:=mul_le_mul_of_nonneg_left (positive_power_max_sum_le hL p hr hdecay hnN) hc
    _ = 4*c:=by ring

theorem material_rhs_sum_le {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*alpha q*L) {n N:ℕ} (hnN:n≤N):
    (∑k∈(Finset.range (N+1)).erase n,
      ((Gamma q L k)^2/(max (R L n) (R L k))^4+
      Gamma q L k*(sourceSpeed q L n+sourceSpeed q L k)/(max (R L n) (R L k))^3+
      h L^beta q*Gamma q L k/(max (R L n) (R L k))^2))≤16*h L^(2*beta q-1):=by
  have hL0:0≤L:=(L_pos_of_log_eight_le hL).le
  have hα:0<alpha q:=alpha_pos hq
  have hν:2<nu q:=two_lt_nu hq
  have hdecay6:Real.log 2≤L*(2*nu q-4):=by
    rw [two_mul_nu_sub_four hq]
    nlinarith [mul_nonneg hL0 hα.le]
  have hdecay4:Real.log 2≤L*((nu q+1+alpha q)-3):=by
    have he:nu q+1+alpha q-3=4*alpha q:=by linarith [nu_add_one_add_alpha_sub_three hq]
    rw [he]
    nlinarith [mul_nonneg hL0 hα.le]
  have hpre:=prefactor_le (q:=q) hL0
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hself:(∑k∈s,Gamma q L k^2/(max (R L n) (R L k))^4)≤4*h L^(2*beta q-1):=by
    have hh:=prefactored_power_max_sum_le (c:=h L^(2*beta q)) hL0 4
      (show (4:ℝ)<2*nu q by linarith) hdecay6 (Real.rpow_pos_of_pos (h_pos L) _).le hnN
    have he:(∑k∈s,Gamma q L k^2/(max (R L n) (R L k))^4)=
        ∑k∈s,(h L^(2*beta q)*R L k^(2*nu q))/(max (R L n) (R L k))^4:=by
      apply Finset.sum_congr rfl
      intro k _
      rw [Gamma_squared_eq]
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_left hpre (by norm_num))
  have hsrc:(∑k∈s,Gamma q L k*sourceSpeed q L k/(max (R L n) (R L k))^3)≤
      4*h L^(2*beta q-1):=by
    have hh:=prefactored_power_max_sum_le (c:=h L^(2*beta q-1)) hL0 3
      (show (3:ℝ)<nu q+1+alpha q by linarith) hdecay4
      (Real.rpow_pos_of_pos (h_pos L) _).le hnN
    have he:(∑k∈s,Gamma q L k*sourceSpeed q L k/(max (R L n) (R L k))^3)=
        ∑k∈s,(h L^(2*beta q-1)*R L k^(nu q+1+alpha q))/(max (R L n) (R L k))^3:=by
      apply Finset.sum_congr rfl
      intro k _
      rw [Gamma_speed_eq hq]
    rw [he]
    exact hh
  have hcubic:(∑k∈s,Gamma q L k/(max (R L n) (R L k))^3)≤
      4*h L^beta q*R L n^(nu q-3):=by
    rw [HierarchyExteriorHessian.other_index_mass_sum_eq hL0 hnN]
    exact ExteriorHierarchyCoarseSums.hessian_mass_sum_le hq hL n (N-n)
  have hobs:sourceSpeed q L n*(∑k∈s,Gamma q L k/(max (R L n) (R L k))^3)≤
      4*h L^(2*beta q-1):=by
    have hv:0≤sourceSpeed q L n:=(div_pos (Gamma_pos q L n) (d_pos q L n)).le
    have hh:=mul_le_mul_of_nonneg_left hcubic hv
    apply hh.trans
    calc
      _ = 4*(sourceSpeed q L n*(h L^beta q*R L n^(nu q-3))):=by ring
      _ = 4*(h L^(2*beta q-1)*R L n^(4*alpha q)):=by rw [observer_speed_eq hq]
      _ ≤ 4*(h L^(2*beta q-1)*1):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ExteriorHierarchySums.radius_power_le_one hL0
          (show 0≤4*alpha q by positivity) n) (Real.rpow_pos_of_pos (h_pos L) _).le) (by norm_num)
      _ = 4*h L^(2*beta q-1):=by ring
  have hshear:h L^beta q*(∑k∈s,Gamma q L k/(max (R L n) (R L k))^2)≤
      4*h L^(2*beta q-1):=by
    have hh:=mul_le_mul_of_nonneg_left
      (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hsep hnN)
      (Real.rpow_pos_of_pos (h_pos L) (beta q)).le
    have he:h L^beta q*(4*h L^beta q)=4*h L^(2*beta q):=by
      rw [show 2*beta q=beta q+beta q by ring,Real.rpow_add (h_pos L)]
      ring
    exact hh.trans (he.trans_le (mul_le_mul_of_nonneg_left hpre (by norm_num)))
  have heq:(∑k∈s,(Gamma q L k^2/(max (R L n) (R L k))^4+
      Gamma q L k*(sourceSpeed q L n+sourceSpeed q L k)/(max (R L n) (R L k))^3+
      h L^beta q*Gamma q L k/(max (R L n) (R L k))^2))=
      (∑k∈s,Gamma q L k^2/(max (R L n) (R L k))^4)+
      sourceSpeed q L n*(∑k∈s,Gamma q L k/(max (R L n) (R L k))^3)+
      (∑k∈s,Gamma q L k*sourceSpeed q L k/(max (R L n) (R L k))^3)+
      h L^beta q*(∑k∈s,Gamma q L k/(max (R L n) (R L k))^2):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  change (∑k∈s,_)≤_
  rw [heq]
  linarith only [hself,hsrc,hobs,hshear]

end EulerLean.Patch.MaterialExteriorHierarchySums
