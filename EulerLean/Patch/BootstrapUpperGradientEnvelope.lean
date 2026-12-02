import EulerLean.Patch.BootstrapAdjacentPhysicalGradient
import EulerLean.Patch.BootstrapDonorTails
import EulerLean.Patch.BootstrapModelPoleTranslation
import EulerLean.Patch.UpperGradientMaterialMeans

/-! The sixth-degree receiver-clock envelope on p. 41, with the extra
inverse-distance cost of a displaced observer on p. 45. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUpperGradientEnvelope
open Scales BootstrapRegimeGeometry Definition41 HierarchyQuietSelectedNeutralUpperC1
open BootstrapModelPoleTranslation

def coefficient (C:Constants) (r:Reference) (A W:ℝ) : ℝ :=
  SourceUpperGradientEnvelope.coefficient (BootstrapAdjacentTaylor.cost C) A
    (BootstrapAdjacentPhysicalGradient.impulseCoefficient C r) (BootstrapDonorTails.impulseCoefficient C r)
    (BootstrapDonorCost.coefficient C r) impulseConstant costConstant (orbitConstant C r)+
    12288*W*(orbitConstant C r+4)

def deepPrice (q L t:ℝ) (k:ℕ) (C:Constants) (r:Reference) : ℝ :=
  let age:=t/tau q L k
  let rd:=tau q L (k+2)/tau q L k
  let G:=radialRatio L (k+1)^(2*nu q)
  let H:=radialRatio L k^(nu q-3)*G
  32*(BootstrapDonorTails.impulseCoefficient C r*(positionRatio q L k)^2*H*(rd*age+age^2))+
    192*(BootstrapDonorCost.coefficient C r*G*(rd+age))

def quietPrice (q L t:ℝ) (k:ℕ) : ℝ :=
  let age:=t/tau q L k
  let ρ:=timeRatio q L k
  32*(impulseConstant*(positionRatio q L k)^2*(ρ*age+age^2))+192*(costConstant*ρ)

theorem pay {q L t s₀ s Dext E A W:ℝ} (k:ℕ) (C:Constants) (r:Reference)
    (h3:3≤q) (hL:0<L) (hK:16≤C.Kout) (hpair:0≤C.Cpair) (hA:0≤A) (hW:0≤W)
    (hδ:C.δloc≤1) (hE:0≤E) (hη:(eta q L (k+1))^2≤1) (hs₀:0≤s₀) (hs:0≤s)
    (hage:t/tau q L k=s₀+s) (hD:D q L k≤2*Dext) :
    let ρ:=timeRatio q L k
    let Aref:=orbitConstant C r*ρ+4*s
    16*BootstrapAdjacentPhysicalGradient.price q L E A t s Dext k C r+
      deepPrice q L t k C r+quietPrice q L t k+
      (36864*C.δloc*radialRatio L k*Aref+12288*W*Aref/D q L k)≤
      coefficient C r A W*(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k := by
  let ρ:=timeRatio q L k
  let σ:=sigma q L k
  let γ:=Gamma q L (k+1)/Gamma q L k
  let x:=σ+(γ/σ)*s
  let G:=radialRatio L (k+1)^(2*nu q)
  let H:=radialRatio L k^(nu q-3)*G
  let τ:=tau q L k
  let rd:=tau q L (k+2)/τ
  let Bn:=(positionRatio q L k)^2
  let An:=τ*Scales.h L^beta q
  let P:=1+s₀+s
  let Z:=UpperGradientMaterialMeans.errorSize q L E s k
  let C₀:=orbitConstant C r
  let Cbase:=SourceUpperGradientEnvelope.coefficient (BootstrapAdjacentTaylor.cost C) A
    (BootstrapAdjacentPhysicalGradient.impulseCoefficient C r) (BootstrapDonorTails.impulseCoefficient C r)
    (BootstrapDonorCost.coefficient C r) impulseConstant costConstant C₀
  have hC₀:0≤C₀:=by
    have hK0:0<C.Kout:=by linarith only [hK]
    dsimp only [C₀,orbitConstant];positivity
  have hR:=radialRatio_pos L k
  have hρ:0<ρ:=timeRatio_pos q L k
  have hρ1:ρ≤1:=(div_le_one (tau_pos q L k)).mpr (HierarchyNeutralTailClock.tau_le h3 hL.le (Nat.le_succ k))
  have hrd:rd≤1:=(div_le_one (tau_pos q L k)).mpr (HierarchyNeutralTailClock.tau_le h3 hL.le (by omega : k≤k+2))
  have hRρ:radialRatio L k≤ρ:=by
    change _≤timeRatio q L k
    rw [timeRatio_eq_radialRatio_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hR (radialRatio_lt_one hL k).le
      ((alpha_le_one_div_twenty_eight h3).trans (by norm_num : (1:ℝ)/28≤1))
  have hG:0≤G:=Real.rpow_nonneg (radialRatio_pos L _).le _
  have hH:0≤H:=mul_nonneg (Real.rpow_nonneg hR.le _) hG
  have hAn:0≤An:=mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)
  have hBn:0≤Bn:=sq_nonneg _
  have hx:0≤x:=add_nonneg (sigma_pos q L k).le (mul_nonneg
    (div_nonneg (div_nonneg (Gamma_pos q L _).le (Gamma_pos q L _).le) (sigma_pos q L k).le) hs)
  have hd:=D_pos hL q k
  have hcost:0≤BootstrapDonorCost.coefficient C r:=(BootstrapDonorCost.coefficient_pos C r).le
  have hK0:0≤C.Kout:=by linarith only [hK]
  have hbase:=SourceUpperGradientEnvelope.bound (A:=An) (B:=Bn) (s₀:=s₀) (s:=s) (x:=x)
    hρ.le hρ1 hrd hAn hBn hG hH hE hη hx hd hD hR.le hRρ hδ hs₀ hs
    (show 0≤BootstrapAdjacentTaylor.cost C by dsimp only [BootstrapAdjacentTaylor.cost];positivity) hA
    (show 0≤BootstrapAdjacentPhysicalGradient.impulseCoefficient C r by dsimp only [BootstrapAdjacentPhysicalGradient.impulseCoefficient];positivity)
    (show 0≤BootstrapDonorTails.impulseCoefficient C r by dsimp only [BootstrapDonorTails.impulseCoefficient];positivity)
    hcost (show 0 ≤ impulseConstant by dsimp only [impulseConstant];positivity)
    (show 0≤costConstant by norm_num [costConstant]) hC₀
  have hspace:1/D q L k≤(1+x)/D q L k:=div_le_div_of_nonneg_right (le_add_of_nonneg_right hx) hd.le
  have hZ:1/D q L k≤Z:=hspace.trans (le_add_of_nonneg_left
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hE hρ.le) hAn) hBn) hG) (mul_nonneg hBn hH)))
  have hP:1≤P:=by change 1≤1+s₀+s;linarith only [hs₀,hs]
  have hsP:s≤P:=by change s≤1+s₀+s;linarith only [hs₀]
  have hP6:P≤P^6:=le_self_pow₀ hP (by decide : (6:ℕ)≠0)
  have hlin:C₀*ρ+4*s≤(C₀+4)*P^6:=by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hρ1.trans hP).trans hP6) hC₀)
      (mul_le_mul_of_nonneg_left (hsP.trans hP6) (by norm_num))
  have hobs:12288*W*(C₀*ρ+4*s)/D q L k≤(12288*W*(C₀+4))*P^6*Z:=by
    calc
      _=(12288*W)*((C₀*ρ+4*s)*(1/D q L k)):=by ring
      _≤(12288*W)*(((C₀+4)*P^6)*Z):=mul_le_mul_of_nonneg_left (mul_le_mul hlin hZ
        (div_nonneg zero_le_one hd.le) (by positivity : 0≤(C₀+4)*P^6)) (by positivity)
      _=_:=by ring
  dsimp only [BootstrapAdjacentPhysicalGradient.price,deepPrice,quietPrice]
  rw [hage]
  exact (le_of_eq (add_assoc _ _ _).symm).trans
    ((add_le_add hbase hobs).trans_eq (by change Cbase*P^6*Z+_*P^6*Z=(Cbase+_)*P^6*Z;ring))

end EulerLean.Patch.BootstrapUpperGradientEnvelope
