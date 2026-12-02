/-
One complete numerical choice BEFORE every core scale, initial profile,
exterior history and Fourier cutoff, source PDF26/87. The SAME analytic
loss handles absolute absorption, the local restart slope and an optional
difference loss chosen after K. The original physical time margin and
initial-radius budget are retained. Small scales satisfy the literal
uniform restart cap R/64 and its initial-graph guard.
No path, crossing, lifespan or completed PDE estimate is assumed.
-/
import EulerLean.Patch.MaterialStrictBootstrapParameters
import EulerLean.Patch.MaterialSmallScaleParameters

noncomputable section
namespace EulerLean.Patch.MaterialContinuationParameters
open Set

theorem choose {A M R ρstar:ℝ} (extraLoss:ℝ→ℝ) (hA:0≤A) (hM:0≤M)
    (hR:0<R) (hρstar:0<ρstar) (hExtra:∀k,0≤extraLoss k):
    ∃K>16*DiskForcingCoefficients.boundConstant*A,∃Kloc>0,∃Λ>0,∃τ>0,∃η₀>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*A+1) ∧ η₀<R/16 ∧
      3*WienerMaterialResidualTame.boundConstant A M*(K+1)<Λ ∧ (3/2:ℝ)*extraLoss K<Λ ∧
      (∀η∈Ioc (0:ℝ) η₀,η≤R/16 ∧ η≤1 ∧ 0<Kloc*η^2 ∧
        Kloc*η^2≤min (R/64) (1/1024:ℝ) ∧
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2≤(Kloc*η^2)/8 ∧
        (K+16*DiskForcingCoefficients.boundConstant*A)*η^2≤1/1024 ∧
        ∀ε:ℝ,ε^2=1→
          (3/2:ℝ)*(32768*|ε| *(Kloc*η^2)+2000*A*η^2)+Kloc*η^2<Λ*η^2) ∧
      ∀s∈Icc (0:ℝ) τ,
        WienerMaterialResidualTame.boundConstant A M*(K+1)*s<
          K-16*DiskForcingCoefficients.boundConstant*A ∧
        Λ*s≤ρstar/4 ∧ 3*ρstar/4≤ρstar-Λ*s ∧ ρstar-Λ*s≤ρstar:=by
  obtain ⟨K,hK,Kloc,hKloc,V,hV,P,hP,hLevel,hAbs,hDiff,hSpeed,hTime⟩:=
    MaterialStrictBootstrapParameters.choose extraLoss hA hM (by norm_num:0≤(0:ℝ)) hρstar hExtra
  simp only [zero_add] at hK hTime
  let Λ:ℝ:=2*V
  let τ:ℝ:=min P (ρstar/(4*Λ))
  have hΛ:0<Λ:=by dsimp only [Λ];positivity
  have hτ:0<τ:=lt_min hP (by positivity)
  have hJK:8*(K+16*DiskForcingCoefficients.boundConstant*A)≤Kloc:=by rw [hLevel];linarith
  obtain ⟨ηstar,hStar,hSmall⟩:=MaterialSmallScaleParameters.choose
    (by positivity : 0<R/2) hKloc hJK
  let η₀:ℝ:=min (ηstar/2) (R/32)
  have hη₀:0<η₀:=lt_min (half_pos hStar) (by positivity)
  have hηR:η₀<R/16:=(min_le_right _ _).trans_lt (by linarith only [hR])
  refine ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,?_,?_,?_,?_⟩
  · exact hAbs.trans_lt (by dsimp only [Λ];linarith only [hV])
  · exact hDiff.trans_lt (by dsimp only [Λ];linarith only [hV])
  · intro η hη
    have hηs:η∈Ioc (0:ℝ) ηstar:=⟨hη.1,hη.2.trans ((min_le_left _ _).trans (half_le_self hStar.le))⟩
    have hs:=hSmall η hηs
    have hCap:Kloc*η^2≤min (R/64) (1/1024:ℝ):=by
      simpa only [div_div,show (2:ℝ)*32=64 from by norm_num] using hs.2.2.2.1
    refine ⟨by linarith only [hs.1,hR],hs.2.1,hs.2.2.1,hCap,hs.2.2.2.2,?_,?_⟩
    · have hh:Kloc*η^2≤1/1024:=hCap.trans (min_le_right _ _)
      linarith only [hs.2.2.2.2,hh]
    · intro ε hε
      have hh:=hSpeed η ε hη.1 hε
      have hp:0<V*η^2:=mul_pos hV (sq_pos_of_pos hη.1)
      dsimp only [Λ]
      nlinarith only [hh,hp]
  · intro s hs
    have hsP:s∈Icc (0:ℝ) P:=⟨hs.1,hs.2.trans (min_le_left _ _)⟩
    have hsR:s≤ρstar/(4*Λ):=hs.2.trans (min_le_right _ _)
    have hcap:=(le_div_iff₀ (by positivity : 0<4*Λ)).mp hsR
    have hp:0≤Λ*s:=mul_nonneg hΛ.le hs.1
    refine ⟨(hTime s hsP).1,?_,?_,by linarith only [hp]⟩ <;> nlinarith only [hcap]

end EulerLean.Patch.MaterialContinuationParameters
