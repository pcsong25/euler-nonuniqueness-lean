/-
The global analytic loss is STRICTLY faster than the actual small local
restart loss, source PDF87. Constants and one physical horizon precede
ALL positive scales and circulation signs. This leaves a genuine positive
analytic gap for every positive restart time, while allowing equality of
the two radii initially. An extra nonnegative loss depending on the
already chosen bootstrap level can enforce the difference estimate too.
No initial positive gap or lifespan is assumed.
-/
import EulerLean.Patch.MaterialUniformBootstrapParameters

noncomputable section
namespace EulerLean.Patch.MaterialStrictBootstrapParameters
open Set

theorem choose {A M J ρstar:ℝ} (extraLoss:ℝ→ℝ) (hA:0≤A) (hM:0≤M) (hJ:0≤J)
    (hρstar:0<ρstar) (hExtra:∀k,0≤extraLoss k):
    ∃K>J+16*DiskForcingCoefficients.boundConstant*A,∃Kloc>0,∃Λ>0,∃τ>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*A+1) ∧
      3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ ∧
      (3/2:ℝ)*extraLoss K≤Λ ∧
      (∀η ε:ℝ,0<η→ε^2=1→
        (3/2:ℝ)*(32768*|ε| *(Kloc*η^2)+2000*A*η^2)+Kloc*η^2<Λ*η^2) ∧
      ∀s∈Icc (0:ℝ) τ,
        WienerMaterialResidualTame.boundConstant A M*(K+1)*s<
          K-(J+16*DiskForcingCoefficients.boundConstant*A) ∧
        3*ρstar/4≤ρstar-Λ*s ∧ ρstar-Λ*s≤ρstar:=by
  obtain ⟨K,hK,Kloc,hKl,V,hV,P,hP,hLevel,hAbs,hSpeed,hBudget⟩:=
    MaterialUniformBootstrapParameters.choose hA hM hJ hρstar
  let Λ:ℝ:=2*V+(3/2)*extraLoss K
  let τ:ℝ:=min P (ρstar/(4*Λ))
  have hX:=hExtra K
  have hΛ:0<Λ:=by dsimp only [Λ];positivity
  have hτ:0<τ:=lt_min hP (by positivity)
  refine ⟨K,hK,Kloc,hKl,Λ,hΛ,τ,hτ,hLevel,?_,?_,?_,?_⟩
  · exact hAbs.trans (by dsimp only [Λ];nlinarith only [hV,hExtra K])
  · dsimp only [Λ];linarith only [hV]
  · intro η ε hη hε
    have hh:=hSpeed η ε hε
    have hp:0<V*η^2:=mul_pos hV (sq_pos_of_pos hη)
    dsimp only [Λ]
    nlinarith only [hh,hp,sq_nonneg η,hExtra K]
  · intro s hs
    have hsP:s∈Icc (0:ℝ) P:=⟨hs.1,hs.2.trans (min_le_left _ _)⟩
    have hsR:s≤ρstar/(4*Λ):=hs.2.trans (min_le_right _ _)
    have hcap:=(le_div_iff₀ (by positivity : 0<4*Λ)).mp hsR
    have hp:0≤Λ*s:=mul_nonneg hΛ.le hs.1
    refine ⟨(hBudget s hsP).1,?_,by linarith only [hp]⟩
    nlinarith only [hcap]

end EulerLean.Patch.MaterialStrictBootstrapParameters
