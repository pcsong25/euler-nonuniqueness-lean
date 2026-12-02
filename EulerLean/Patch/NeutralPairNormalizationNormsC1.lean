import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Patch.NeutralPairSourceNorms

/-!
# Literal neutral-pair A including its cross-center quotient under source normalization

Source PDF23--25, (3.11). The SAME unshifted x=d*y, t=tin+tau*s
and velocity factor tau/d scale the cross-center quotient by tau,
INCLUDING coincident centers. Genuine raw finite spatial norms are proved
before the literal pair A=max(raw norm, quotient) is scaled. This does
not drop the quotient or infer it from disjoint receiving balls.
No flow, field identity, time jet, budget or concentration is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairNormalizationNormsC1
open Set Filter MeasureTheory MaterialStreamHessian SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem crossRatio {d τ:ℝ} (hd:0<d) (hτ:0≤τ) (tin s:ℝ)
    (b:Fin 2→ℝ→Plane) (V:ℝ→Plane→Plane) :
    NeutralPairSourceNorms.crossRatio (centers tin τ d b) (velocity tin τ d V) s=
      τ*NeutralPairSourceNorms.crossRatio b V (time tin τ s):=by
  have he (i:Fin 2):velocity tin τ d V s (centers tin τ d b i s)=
      (τ/d) • V (time tin τ s) (b i (time tin τ s)):=by
    dsimp only [velocity,centers]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  unfold NeutralPairSourceNorms.crossRatio
  rw [he 0,he 1,←smul_sub]
  simp only [centers,←smul_sub,norm_smul,Real.norm_of_nonneg (div_nonneg hτ hd.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  calc
    _=τ*(d⁻¹*d)*(‖V (time tin τ s) (b 0 (time tin τ s))-
      V (time tin τ s) (b 1 (time tin τ s))‖/‖b 0 (time tin τ s)-b 1 (time tin τ s)‖):=by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _=_:=by rw [inv_mul_cancel₀ hd.ne',mul_one]

theorem spatial_norms {d Γ τ r:ℝ} (hd:0<d) (hΓ:0<Γ) (hτ:τ=d^2/Γ) (hr:0<r)
    (tin s:ℝ) (b:Fin 2→ℝ→Plane) (V:ℝ→Plane→Plane)
    {U:Set Plane} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (V (time tin τ s)) U)
    (hTube:∀i x,x∈Metric.closedBall (b i (time tin τ s)) (2*(d*r))→x∈U) :
    let t:=time tin τ s
    let bn:=centers tin τ d b
    let Vn:=velocity tin τ d V
    let Np:=SourceExteriorNormIdentification.neighborhood (2*(d*r)) b t
    let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) bn s
    eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict Np)<⊤ ∧
    eLpNorm (fderiv ℝ (fderiv ℝ (V t))) ⊤ ((volume:Measure Plane).restrict Np)<⊤ ∧
    eLpNorm (fderiv ℝ (Vn s)) ⊤ ((volume:Measure Plane).restrict Nn)<⊤ ∧
    eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ ((volume:Measure Plane).restrict Nn)<⊤ ∧
    NeutralPairSourceNorms.spatialNorm r bn Vn s=τ*NeutralPairSourceNorms.spatialNorm (d*r) b V t ∧
    NeutralPairSourceNorms.hessianNorm r bn Vn s=(τ*d)*NeutralPairSourceNorms.hessianNorm (d*r) b V t:=by
  have hτp:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have hRad:d*(2*r)=2*(d*r):=by ring
  have hh:=SourceNormalizationNormsC1.spatial_norms hd hΓ hτ (mul_pos (by norm_num:(0:ℝ)<2) hr)
    tin s b V hU hV (by simpa only [hRad] using hTube)
  rw [hRad] at hh
  obtain ⟨hAp,hHp,hAn,hHn,_,_,_,_,_,_,hA,hH⟩:=hh
  refine ⟨hAp,hHp,hAn,hHn,?_,hH⟩
  change max (SourceExteriorNormIdentification.spatialNorm (2*r) _ _ s)
      (NeutralPairSourceNorms.crossRatio _ _ s)=
    τ*max (SourceExteriorNormIdentification.spatialNorm (2*(d*r)) b V (time tin τ s))
      (NeutralPairSourceNorms.crossRatio b V (time tin τ s))
  rw [hA,crossRatio hd hτp.le]
  exact (mul_max_of_nonneg _ _ hτp.le).symm

end EulerLean.Patch.NeutralPairNormalizationNormsC1
