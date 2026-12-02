import EulerLean.Patch.BootstrapStrictEventClock
import EulerLean.Patch.BootstrapStrictGraphGuards
import EulerLean.Patch.BootstrapPositiveDeadline

/-! Choice of the adjustable comparison fields after the geometry and the
common coefficient of the auxiliary estimates have been fixed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapGrowthComparisonChoice
open Set Filter Euler Vortex Scales BootstrapRegimeGeometry

def comparison (C:BootstrapRegimeGeometry.Constants) {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4)
    (cw Cw ent A:ℝ):BootstrapRegimeComparison.Constants :=
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  let Cs:=1+max 1 (BootstrapPositiveDeadline.coefficient C.hStar cw ent)
  {cw,Cw,CE:=A,Cθ:=A,Cg:=K.Cg,κ,Λ:=K.Λ,sEnt:=ent,Csched:=Cs,
   Cclock:=BootstrapStrictEventClock.coefficient Cs C.Tplus}

theorem admissible (C:BootstrapRegimeGeometry.Constants) (hC:C.positive) {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4)
    {cw Cw ent A:ℝ} (hcw:0<cw) (hCw:cw<Cw) (hent:0<ent) (hA:1≤A):
    let B:=comparison C hκ hκmax cw Cw ent A
    B.admissible ∧ BootstrapPositiveDeadline.coefficient C.hStar B.cw B.sEnt≤B.Csched := by
  let K:=BootstrapCommonGraphs.selected hκ hκmax
  have hv:K.valid κ:=BootstrapCommonGraphs.valid hκ hκmax
  let d:=BootstrapPositiveDeadline.coefficient C.hStar cw ent
  have hmax:1≤max 1 d:=le_max_left ..
  have hd:d≤max 1 d:=le_max_right ..
  have hT:=hC.2.2.2.2.2.2.2.1
  have hCs:0<1+max 1 d:=by linarith only [hmax]
  have hclock:0<BootstrapStrictEventClock.coefficient (1+max 1 d) C.Tplus:=by
    dsimp only [BootstrapStrictEventClock.coefficient];linarith only [hCs,hT]
  exact ⟨⟨hcw,hCw,zero_lt_one.trans_le hA,zero_lt_one.trans_le hA,zero_lt_one.trans_le hv.2.2.2.2.2.2.2.2.2.2.1,
    hκ,hκmax,hv.2.2.2.2.2.2.2.2.2.1,hent,hCs,hclock⟩,show d≤1+max 1 d by linarith only [hd]⟩

end EulerLean.Patch.BootstrapGrowthComparisonChoice
