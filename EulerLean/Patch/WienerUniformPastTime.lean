import EulerLean.Patch.WienerUniformRestartTime

/-!
# A genuine past restart covers an interior physical time

Source PDF86--87 global regularity. The already proved uniform horizon
gives a positive physical step BEFORE all available profiles. A past
start is chosen so that the target lies strictly inside BOTH that
actual constructor horizon and the remaining original physical interval.
The exterior window and radius parameters are fixed throughout.

This is numerical clock geometry, with a literal constructor-horizon
equality; it assumes no local graph, ODE or existence callback and does
not itself construct a patch. The actual restart producer supplies that
horizon and all analytic data in the subsequent source application.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformPastTime
open Set

theorem exists_past {H t ε κmin ρ δ r A η U eStop:ℝ}
    (ht:t∈Ioo (0:ℝ) H) (hρ:0<ρ) (hrk:ρ<κmin) (hδ:0<δ)
    (hr:0<r) (hA:0≤A) (hU:0≤U) (hη:0<η) (hStop:0<eStop):
    ∃a∈Ico (0:ℝ) t,∃P>0,P≤δ ∧ a+P≤H ∧
      ∀κ T:ℝ,κmin≤κ→T=WienerUniformRestartNormal.horizon ε κ ρ P r A η U eStop→
        (t-a)/η^2∈Ioo (0:ℝ) (min T ((H-a)/η^2)):=by
  let P:=min δ ((H-t)/2)
  have hP:0<P:=lt_min hδ (half_pos (sub_pos.mpr ht.2))
  obtain ⟨d,hd,hTime⟩:=WienerUniformRestartTime.exists_common_time
    (ε:=ε) hρ hrk hP hr hA hU hη hStop
  let e:=min (t/2) (d/2)
  let a:=t-e
  have he:0<e:=lt_min (half_pos ht.1) (half_pos hd)
  have het:e≤t/2:=min_le_left _ _
  have hed:e≤d/2:=min_le_right _ _
  have ha:0≤a:=by dsimp only [a];linarith only [het,ht.1]
  have hat:a<t:=by dsimp only [a];linarith only [he]
  have hEnd:a+P≤H:=by
    have hh:P≤(H-t)/2:=min_le_right _ _
    linarith only [hat,hh,ht.2]
  refine ⟨a,⟨ha,hat⟩,P,hP,min_le_left _ _,hEnd,?_⟩
  intro κ T hκ hT
  have hTf:d≤η^2*T:=hTime κ P T hκ le_rfl hT
  have hηsq:0<η^2:=sq_pos_of_pos hη
  refine ⟨div_pos (sub_pos.mpr hat) hηsq,lt_min ?_ ?_⟩
  · apply (div_lt_iff₀ hηsq).mpr
    dsimp only [a]
    nlinarith only [hed,hd,hTf]
  · exact (div_lt_div_iff_of_pos_right hηsq).mpr (sub_lt_sub_right ht.2 a)

end EulerLean.Patch.WienerUniformPastTime
