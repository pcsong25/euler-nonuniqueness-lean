import EulerLean.Patch.BootstrapOutgoingPairReference
import EulerLean.Patch.ActualReceiverModelPoleChangeC1
import Batteries.Tactic.OpenPrivate

/-! Dependence of the signed isolated quadrupole on the observing line.
The orbit, outgoing direction and far-field constant are fixed together. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapModelPoleTranslation
open Set MeasureTheory Euler Vortex ConfigurationField Scales SignedMoment RemoteGradient
open BootstrapRegimeGeometry Definition41 BootstrapOutgoingPairReference ReceiverCoefficient
open private contraction_pole_difference from EulerLean.Patch.ActualReceiverModelPoleChangeC1

def orbitConstant (C:Constants) (r:Reference) : ℝ :=
  4*‖OutgoingAsymptotics.midpointLimit (normalizedShift r)‖+4224/C.Kout

theorem moment {C:Constants} {r:Reference} (hr:r.valid C) (hK:16≤C.Kout)
    {ρ:ℝ} (hρ:0<ρ) (θ:ℝ) {s:ℝ} (hs:0≤s) :
    0≤orbitConstant C r ∧ ‖actualMoment (normalizedShift r) ρ θ s‖≤orbitConstant C r*ρ+4*s := by
  obtain ⟨ha,hjet,hA,hV,hU,hC,hR,hdir⟩:=normalized_shift hr hK
  let u:=normalizedShift r
  let e:=rotation (Circle.exp θ) 1
  have hrem:=actual_scaled_rotated_moment_remainder_bound ha hK (fun v hv=>(hjet v hv).2)
    (fun v hv=>(hjet v hv).1) hA hV hU hC hR θ ρ hρ s hs
  rw [hdir] at hrem
  change ‖actualMoment u ρ θ s-(2*s) • modeTensor e‖≤ρ*orbitConstant C r at hrem
  have he:‖e‖=1:=by simp [e]
  have hperp:‖perp e‖=1:=by simpa only [perp,norm_mul,Complex.norm_I,one_mul] using he
  have hmode:‖modeTensor e‖≤2:=by
    simpa only [modeTensor,norm_tensor,he,hperp,one_mul,one_add_one_eq_two] using
      norm_add_le (tensor e (perp e)) (tensor (perp e) e)
  have hlead:‖(2*s) • modeTensor e‖≤4*s:=by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*s)]
    exact (mul_le_mul_of_nonneg_left hmode (by positivity)).trans_eq (by ring)
  have hh:=norm_add_le (actualMoment u ρ θ s-(2*s) • modeTensor e) ((2*s) • modeTensor e)
  rw [sub_add_cancel] at hh
  exact ⟨nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hrem) hρ,
    hh.trans ((add_le_add hrem hlead).trans_eq (by ring))⟩

theorem estimate {C:Constants} {r:Reference} (hr:r.valid C) (hK:16≤C.Kout)
    {ρ γ ε:ℝ} (hρ:0<ρ) (hε:0<ε) (θ:ℝ) {s:ℝ} (hs:0≤s)
    (x v:Plane) (hx:0<‖x‖) (hv:‖v‖≤‖x‖/2) (hscale:γ^2/‖x‖^4≤16*ε) :
    let M:=γ^2 • actualMoment (normalizedShift r) ρ θ s
    x≠0 ∧ x-v≠0 ∧ ‖thirdContraction x M-thirdContraction (x-v) M‖/ε≤
      6144*(‖v‖/‖x‖)*(orbitConstant C r*ρ+4*s) := by
  let A:=orbitConstant C r*ρ+4*s
  let M:=γ^2 • actualMoment (normalizedShift r) ρ θ s
  have hm:=moment hr hK hρ θ hs
  have hA:0≤A:=(norm_nonneg _).trans hm.2
  have hM:‖M‖≤γ^2*A:=by
    dsimp only [M]
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg γ)]
    exact mul_le_mul_of_nonneg_left hm.2 (sq_nonneg γ)
  obtain ⟨hx0,hy0,hDiff⟩:=contraction_pole_difference hx rfl hv M
  have hPay:γ^2/‖x‖^4/ε≤16:=(div_le_iff₀ hε).mpr hscale
  refine ⟨hx0,hy0,?_⟩
  calc
    ‖thirdContraction x M-thirdContraction (x-v) M‖/ε≤(384*‖v‖*(γ^2*A)/‖x‖^5)/ε:=by
      apply div_le_div_of_nonneg_right _ hε.le
      exact hDiff.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by positivity)) (pow_nonneg hx.le 5))
    _=(384*(‖v‖/‖x‖)*A)*(γ^2/‖x‖^4/ε):=by field_simp
    _≤(384*(‖v‖/‖x‖)*A)*16:=mul_le_mul_of_nonneg_left hPay (by positivity)
    _=_:=by dsimp only [A];ring

end EulerLean.Patch.BootstrapModelPoleTranslation
