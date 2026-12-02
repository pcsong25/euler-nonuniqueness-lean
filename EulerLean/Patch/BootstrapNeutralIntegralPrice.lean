import EulerLean.Patch.ReceiverCoarseWeightedIntegral

/-! The common neutral Green estimate for the centered impulse norm and
the coarser maximum. The rate is only needed almost everywhere in the
interior. The polynomial retains the original age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNeutralIntegralPrice
open Set Filter MeasureTheory Vortex CurrentWeightedDifferenceIntegral
open private weighted_polynomial from EulerLean.Patch.ReceiverCoarseWeightedIntegral

theorem exists_bound (M:ℝ) (hM:0≤M) :
    ∃C≥(1:ℝ),∀{a Y P:ℝ→ℝ} {S s₀ σ V D F:ℝ},
      0≤S → s₀∈Icc (0:ℝ) 1 → 0≤σ → 0≤V → 0≤D → 0≤F →
      IntegrableOn a (Icc 0 S) → (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a s) →
      ContinuousOn P (Icc 0 S) → (∀s∈Ioo (0:ℝ) S,0≤P s) → Y 0∈Icc (0:ℝ) σ →
      (∀v∈Icc (0:ℝ) S,Y v≤Y 0+∫s in 0..v,P s) →
      (∀s∈Ioo (0:ℝ) S,weight a s*P s≤M*(3*D*F+V)+(M*σ)*(weight a s*(1+s₀+s)^4)) →
      ∀v∈Icc (0:ℝ) S,weight a v*Y v≤C*(σ+V)+C*D*F := by
  obtain ⟨W,hW,row⟩:=weighted_polynomial lambda_pos 4
  let l:=4*M/lambda
  let c:=1+4*l+16*M*W
  have hl:0≤l:=div_nonneg (mul_nonneg (by norm_num) hM) lambda_pos.le
  have hw:0≤16*M*W:=mul_nonneg (mul_nonneg (by norm_num) hM) hW.le
  have hc:1≤c:=by dsimp only [c];linarith only [hl,hw]
  refine ⟨c,hc,?_⟩
  intro a Y P S s₀ σ V D F hS hs₀ hσ hV hD hF ha hlower hP hP₀ hinit hi hprice v hv
  have hh:=row hS (mul_nonneg hM (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) hF) hV))
    (mul_nonneg hM hσ) hs₀.1 (hP.integrableOn_compact isCompact_Icc) hP₀ hinit.1 hi ha hlower hprice v hv
  have hp:(1+s₀)^4≤16:=by
    calc (1+s₀)^4≤(2:ℝ)^4:=pow_le_pow_left₀ (by linarith only [hs₀.1]) (by linarith only [hs₀.2]) _
         _=16:=by norm_num
  have heq:4*(M*(3*D*F+V))/lambda=l*(3*D*F+V):=by dsimp only [l];ring
  rw [heq] at hh
  have hpoly:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hM hσ)) hW.le
  have h1:(1+16*M*W)≤c:=by dsimp only [c];linarith only [hl]
  have h2:l≤c:=by dsimp only [c];linarith only [hl,hw]
  have h3:3*l≤c:=by dsimp only [c];linarith only [hl,hw]
  nlinarith only [hh,hpoly,hinit.2,mul_le_mul_of_nonneg_right h1 hσ,
    mul_le_mul_of_nonneg_right h2 hV,mul_le_mul_of_nonneg_right h3 (mul_nonneg hD hF)]

end EulerLean.Patch.BootstrapNeutralIntegralPrice
