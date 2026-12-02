import EulerLean.Patch.SeparatedCanonicalAllDerivatives
import EulerLean.Scales.Hierarchy
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# All spatial orders of the actual same-index companion field

Source: PDF pages30--32, the same-index spatial prerequisite of(4.5).
The actual other components' active pole gap first gives integrability
of their ORIGINAL signed kernel and DK rows. The genuine local Cauchy
estimate proves every component C-infinity; finite derivative linearity
then identifies the ORIGINAL iterated derivatives of their signed sum.
The triangle inequality and the four-slot bound give
8*4^nu*nu!*Gamma/(c*d)^(nu+1), including order zero.

For nu>=1, the EXACT physical clock tau=d^2/Gamma converts this to
(8/c)*(4/c)^nu*nu!/(tau*d^(nu-1)). The hierarchy corollary uses the original
Gamma_k,d_k,tau_k without changing any scale or age. Only actual current
L1 probability components and the active gap enter. No density height,
source smoothness, spatial jet, incoming derivative bound, centroid
velocity, material-time derivative or joint space-time regularity is
assumed. Remote other-index fields and the material half of(4.5) are
separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.CompanionPatchAllDerivatives
open Set MeasureTheory Euler

/-- Keep every genuine same-index companion canonical field and its original sign. -/
def field (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→Plane→ℝ) (i:Fin 4) (x:Plane):Plane:=
  ∑j∈Finset.univ.erase i,(Γ*ε j) • canonicalVelocity (μ j) x

theorem all_orders {Γ c d:ℝ} (hΓ:0≤Γ) (hc:0<c) (hd:0<d)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:Fin 4→Plane→ℝ) (i:Fin 4) (x:Plane)
    (h1:∀j∈Finset.univ.erase i,Integrable (μ j) volume)
    (hpos:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),0≤μ j y)
    (hmass:∀j∈Finset.univ.erase i,(∫y:Plane,μ j y)=1)
    (hgap:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→c*d≤‖x-y‖)
    (ν:ℕ):
    (∀j∈Finset.univ.erase i,
      Integrable (fun y:Plane=>((Γ*ε j)*μ j y) • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Γ*ε j)*μ j y) • fderiv ℝ kernel (x-y)) volume) ∧
    ContDiffAt ℝ (⊤:ℕ∞) (field Γ ε μ i) x ∧
    iteratedFDeriv ℝ ν (field Γ ε μ i) x=
      ∑j∈Finset.univ.erase i,(Γ*ε j) • iteratedFDeriv ℝ ν (canonicalVelocity (μ j)) x ∧
    ‖iteratedFDeriv ℝ ν (field Γ ε μ i) x‖≤8*4^ν*(ν.factorial:ℝ)*Γ/(c*d)^(ν+1):=by
  let s:=Finset.univ.erase i
  have hEach (j:Fin 4) (hj:j∈s):=
    SeparatedCanonicalAllDerivatives.all_orders (h1 j hj) (hpos j hj) (hmass j hj)
      (mul_pos hc hd) (hgap j hj) ν
  have hC (j:Fin 4) (hj:j∈s):ContDiffAt ℝ (⊤:ℕ∞) (canonicalVelocity (μ j)) x:=
    (hEach j hj).2.2.1
  have hν:(ν:WithTop ℕ∞)≤(⊤:ℕ∞):=by exact_mod_cast (show (ν:ℕ∞)≤⊤ from le_top)
  have hRows:∀j∈s,
      Integrable (fun y:Plane=>((Γ*ε j)*μ j y) • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Γ*ε j)*μ j y) • fderiv ℝ kernel (x-y)) volume:=by
    intro j hj
    constructor
    · exact ((hEach j hj).1.smul (Γ*ε j)).congr
        (Filter.Eventually.of_forall (fun y=>by simp only [Pi.smul_apply,mul_smul]))
    · exact ((hEach j hj).2.1.smul (Γ*ε j)).congr
        (Filter.Eventually.of_forall (fun y=>by simp only [Pi.smul_apply,mul_smul]))
  have hFinite:ContDiffAt ℝ (⊤:ℕ∞) (field Γ ε μ i) x:=
    ContDiffAt.sum (fun j hj=>(hC j hj).const_smul (Γ*ε j))
  have hJet:iteratedFDeriv ℝ ν (field Γ ε μ i) x=
      ∑j∈s,(Γ*ε j) • iteratedFDeriv ℝ ν (canonicalVelocity (μ j)) x:=by
    change iteratedFDeriv ℝ ν (fun z=>∑j∈s,(Γ*ε j) • canonicalVelocity (μ j) z) x=_
    rw [iteratedFDeriv_fun_sum_apply
      (fun j hj=>((hC j hj).const_smul (Γ*ε j)).of_le hν)]
    apply Finset.sum_congr rfl
    intro j hj
    exact iteratedFDeriv_const_smul_apply' ((hC j hj).of_le hν)
  refine ⟨hRows,hFinite,hJet,?_⟩
  let B:ℝ:=Γ*((ν.factorial:ℝ)*(2/(c*d))/(c*d/4)^ν)
  have hB:0≤B:=by dsimp only [B];positivity
  have hTerm:∀j∈s,‖(Γ*ε j) • iteratedFDeriv ℝ ν (canonicalVelocity (μ j)) x‖≤B:=by
    intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hΓ,hε j,mul_one]
    exact mul_le_mul_of_nonneg_left (hEach j hj).2.2.2 hΓ
  rw [hJet]
  calc
    _≤∑j∈s,B:=(norm_sum_le _ _).trans (Finset.sum_le_sum hTerm)
    _=3*B:=by simp [s,Finset.card_erase_of_mem]
    _≤4*B:=by linarith only [hB]
    _=8*4^ν*(ν.factorial:ℝ)*Γ/(c*d)^(ν+1):=by
      dsimp only [B]
      rw [div_pow,pow_succ]
      field_simp [hc.ne',hd.ne']
      ring

/-- The source physical time factor is an identity, not an additional estimate. -/
theorem clock_form_eq {Γ c d:ℝ} (hΓ:0<Γ) (hc:0<c) (hd:0<d)
    {ν:ℕ} (hν:1≤ν):
    8*4^ν*(ν.factorial:ℝ)*Γ/(c*d)^(ν+1)=
      (8/c)*(4/c)^ν*(ν.factorial:ℝ)/((d^2/Γ)*d^(ν-1)):=by
  have hpow:d^(ν+1)=d^2*d^(ν-1):=by
    rw [←pow_add]
    congr 1
    omega
  simp only [mul_pow,div_pow]
  rw [hpow,pow_succ]
  field_simp [hΓ.ne',hc.ne',hd.ne']

theorem physical_bound {Γ c d:ℝ} (hΓ:0<Γ) (hc:0<c) (hd:0<d)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:Fin 4→Plane→ℝ) (i:Fin 4) (x:Plane)
    (h1:∀j∈Finset.univ.erase i,Integrable (μ j) volume)
    (hpos:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),0≤μ j y)
    (hmass:∀j∈Finset.univ.erase i,(∫y:Plane,μ j y)=1)
    (hgap:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→c*d≤‖x-y‖)
    {ν:ℕ} (hν:1≤ν):
    ContDiffAt ℝ (⊤:ℕ∞) (field Γ ε μ i) x ∧
      ‖iteratedFDeriv ℝ ν (field Γ ε μ i) x‖≤
        (8/c)*(4/c)^ν*(ν.factorial:ℝ)/((d^2/Γ)*d^(ν-1)):=by
  have hh:=all_orders hΓ.le hc hd ε hε μ i x h1 hpos hmass hgap ν
  exact ⟨hh.2.1,hh.2.2.2.trans_eq (clock_form_eq hΓ hc hd hν)⟩

theorem hierarchy_bound (q L:ℝ) (k:ℕ) {c:ℝ} (hc:0<c)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:Fin 4→Plane→ℝ) (i:Fin 4) (x:Plane)
    (h1:∀j∈Finset.univ.erase i,Integrable (μ j) volume)
    (hpos:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),0≤μ j y)
    (hmass:∀j∈Finset.univ.erase i,(∫y:Plane,μ j y)=1)
    (hgap:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→c*Scales.d q L k≤‖x-y‖)
    {ν:ℕ} (hν:1≤ν):
    ContDiffAt ℝ (⊤:ℕ∞) (field (Scales.Gamma q L k) ε μ i) x ∧
      ‖iteratedFDeriv ℝ ν (field (Scales.Gamma q L k) ε μ i) x‖≤
        (8/c)*(4/c)^ν*(ν.factorial:ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1)):=by
  exact physical_bound (Scales.Gamma_pos q L k) hc (Scales.d_pos q L k)
    ε hε μ i x h1 hpos hmass hgap hν

end EulerLean.Patch.CompanionPatchAllDerivatives
