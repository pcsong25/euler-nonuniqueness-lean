import EulerLean.Patch.WienerUniformRestartNormal

/-!
# One positive physical restart time before all local states

For a fixed positive eta, a fixed lower available strip and lower
remaining physical window give one positive physical step before all
larger available strips/windows, centers, initial graphs and cutoffs.
The actual constructors supply the literal horizon equality used here.
This numerical quantifier extraction does not claim a step uniform in
eta or a global continuation theorem.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformRestartTime

/-- The same positive physical step works for every actual uniform
restart whose available strip and remaining window have these lower bounds. -/
theorem exists_common_time {ε κ₀ ρ P₀ r A η U eStop:ℝ}
    (hρ:0<ρ) (hrk:ρ<κ₀) (hP:0<P₀) (hr:0<r) (hA:0≤A) (hU:0≤U)
    (hη:0<η) (hStop:0<eStop):
    ∃δ>0,∀κ P T:ℝ,κ₀≤κ→P₀≤P→
      T=WienerUniformRestartNormal.horizon ε κ ρ P r A η U eStop→δ≤η^2*T:=by
  let T₀:=WienerUniformRestartNormal.horizon ε κ₀ ρ P₀ r A η U eStop
  have hT₀:0<T₀:=WienerUniformRestartNormal.horizon_pos hρ hrk hP hr hA hU hη hStop
  refine ⟨η^2*T₀,mul_pos (sq_pos_of_pos hη) hT₀,?_⟩
  intro κ P T hκ hP hT
  rw [hT]
  exact mul_le_mul_of_nonneg_left
    (WienerUniformRestartNormal.horizon_mono hκ hP hA hStop) (sq_nonneg η)

end EulerLean.Patch.WienerUniformRestartTime
