/-
One physical-time horizon and slow-strip constants chosen BEFORE all
scales, circulations and coefficient cutoffs, source PDF87. The level
used for local restart is large enough for the derived ORIGINAL graph
bound. The global slope dominates both the actual nonlinear absorption
requirement and the exact small-threshold local slope. One physical
horizon keeps the desired strip above three quarters of its initial
radius and leaves strict first-contact margin. These are only parameter
choices; actual path existence and global continuation are separate.
-/
import EulerLean.Patch.WienerMaterialResidualTame

noncomputable section
namespace EulerLean.Patch.MaterialUniformBootstrapParameters
open Set

theorem choose {A M J ρstar:ℝ} (hA:0≤A) (hM:0≤M) (hJ:0≤J) (hρstar:0<ρstar):
    ∃K>J+16*DiskForcingCoefficients.boundConstant*A,∃Kloc>0,∃Λ>0,∃τ>0,
      Kloc=8*(K+16*DiskForcingCoefficients.boundConstant*A+1) ∧
      3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ ∧
      (∀η ε:ℝ,ε^2=1→
        (3/2:ℝ)*(32768*|ε| *(Kloc*η^2)+2000*A*η^2)+Kloc*η^2≤Λ*η^2) ∧
      ∀s∈Icc (0:ℝ) τ,
        WienerMaterialResidualTame.boundConstant A M*(K+1)*s<
          K-(J+16*DiskForcingCoefficients.boundConstant*A) ∧
        3*ρstar/4≤ρstar-Λ*s ∧ ρstar-Λ*s≤ρstar:=by
  have hCd:=DiskForcingCoefficients.boundConstant_pos.le
  let F:ℝ:=16*DiskForcingCoefficients.boundConstant*A
  have hF:0≤F:=by dsimp only [F];positivity
  let C:ℝ:=WienerMaterialResidualTame.boundConstant A M
  have hC:0≤C:=zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA hM)
  let K:ℝ:=J+F+1
  have hK:0≤K:=by dsimp only [K];positivity
  let Kloc:ℝ:=8*(K+F+1)
  have hKl:0<Kloc:=by dsimp only [Kloc];positivity
  let V:ℝ:=(3/2:ℝ)*(32768*Kloc+2000*A)+Kloc
  have hV:0≤V:=by dsimp only [V];positivity
  let Λ:ℝ:=3*C*(K+1)+V+1
  have hΛ:0<Λ:=by dsimp only [Λ];positivity
  let τ:ℝ:=min (1/(2*(C*(K+1)+1))) (ρstar/(4*(Λ+1)))
  have hτ:0<τ:=lt_min (by positivity) (by positivity)
  refine ⟨K,by dsimp only [K,F];linarith,Kloc,hKl,Λ,hΛ,τ,hτ,rfl,?_,?_,?_⟩
  · change 3*C*(K+1)≤Λ
    dsimp only [Λ]
    linarith only [hV]
  · intro η ε hε
    have he:|ε|=1:=by nlinarith only [sq_abs ε,hε,abs_nonneg ε]
    have hv:V≤Λ:=by
      have hc:0≤3*C*(K+1):=by positivity
      dsimp only [Λ]
      linarith only [hc]
    have hh:=mul_le_mul_of_nonneg_right hv (sq_nonneg η)
    rw [he]
    convert! hh using 1
    dsimp only [V]
    ring
  · intro s hs
    have hOne:s≤1/(2*(C*(K+1)+1)):=hs.2.trans (min_le_left _ _)
    have hOne':=(le_div_iff₀ (by positivity : 0<2*(C*(K+1)+1))).mp hOne
    have hTwo:s≤ρstar/(4*(Λ+1)):=hs.2.trans (min_le_right _ _)
    have hTwo':=(le_div_iff₀ (by positivity : 0<4*(Λ+1))).mp hTwo
    have hTs:0≤Λ*s:=mul_nonneg hΛ.le hs.1
    refine ⟨?_,?_,by linarith only [hTs]⟩
    · change C*(K+1)*s<K-(J+F)
      dsimp only [K]
      nlinarith only [hOne',hs.1]
    · nlinarith only [hTwo',hs.1]

end EulerLean.Patch.MaterialUniformBootstrapParameters
