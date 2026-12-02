import EulerLean.Euler.MovingAffineFlow
import EulerLean.Patch.RadialOsgoodBoundaryTransport

/-!
# Identifying the actual conjugated physical maps with the core point flow

The SAME physical point maps have their genuine original clock jets.
The center needs only actual closed-time continuity and its true mean
jet on the interior. MovingAffineFlow derives the full core ODE there.
Its actual speed bound and closed continuity imply genuine Lipschitz/AC
trajectories; the proved prescribed-field Osgood uniqueness identifies
them with the ORIGINAL constructed core point flow at EVERY closed time.

No endpoint raw center derivative or smooth moving-frame stream is
assumed. The displayed qualitative core field bounds and actual physical
point-map jets are ordinary analytic inputs, supplied by the separately
constructed physical flow and literal core field. No incoming core flow,
canonicality, measure preservation, patch transport or PDE is assumed.
-/

noncomputable section
namespace EulerLean.Euler.MovingAffineFlowIdentification
open Set Filter MeasureTheory MovingAffineFlow
open scoped Topology

theorem forward_eq_pointFlow {η T U A C : ℝ} (hη : 0<η) (hT : 0<T)
    (hU : 0≤U) (hA : 0<A) (hC : 0≤C) (hRange : 1+2*U*T≤A)
    {b : Plane} {c mean : ℝ → Plane} {X u : ℝ → Plane → Plane}
    (hW : ContinuousOn (Function.uncurry (velocity η c mean u)) (Icc 0 T ×ˢ univ))
    (hSpeed : ∀s∈Icc (0:ℝ) T,∀y,‖velocity η c mean u s y‖≤U)
    (hMod : ∀s∈Icc (0:ℝ) T,∀x y,‖x-y‖≤A→
      ‖velocity η c mean u s x-velocity η c mean u s y‖≤C*Osgood.osgoodModulus A ‖x-y‖)
    (hc : ContinuousOn c (Icc 0 T)) (hc0 : c 0=b)
    (hcD : ∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • mean s) s)
    (hX0 : ∀x,X 0 x=x)
    (hXC1 : ∀x,ContDiff ℝ 1 (fun t ↦ X t x))
    (hXD : ∀t∈Icc (0:ℝ) (η^2*T),∀x,HasDerivAt (fun s ↦ X s x) (u t (X t x)) t) :
    ∀s∈Icc (0:ℝ) T,∀y,forward η b c X s y=
      IntervalContinuousFlow.forward T (velocity η c mean u) s y := by
  let W := velocity η c mean u
  have hClock (s : ℝ) (hs : s∈Icc (0:ℝ) T) : η^2*s∈Icc (0:ℝ) (η^2*T) :=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  have hJet (y : Plane) (s : ℝ) (hs : s∈Ioo (0:ℝ) T) :
      HasDerivAt (fun t ↦ forward η b c X t y) (W s (forward η b c X s y)) s :=
    hasDerivAt_forward_of_center_rate hη.ne' (hcD s hs)
      (hXD _ (hClock s (Ioo_subset_Icc_self hs)) (physical η b y))
  have hCont (y : Plane) : ContinuousOn (fun t ↦ forward η b c X t y) (Icc 0 T) :=
    continuousOn_forward hc (fun x ↦ (hXC1 x).continuous.continuousOn) y
  have hAC (y : Plane) : AbsolutelyContinuousOnInterval (fun t ↦ forward η b c X t y) 0 T := by
    have hl := Patch.RadialOsgoodBoundaryTransport.lipschitz_of_interior_jets hT hU (hCont y)
      (hJet y) (fun s hs ↦ hSpeed s (Ioo_subset_Icc_self hs) _)
    have hl' : LipschitzOnWith ⟨U,hU⟩ (fun t ↦ forward η b c X t y) (uIcc 0 T) := by
      simpa only [uIcc_of_le hT.le] using hl
    exact hl'.absolutelyContinuousOnInterval
  have hEqual (y : Plane) : ∀s∈Icc (0:ℝ) T,forward η b c X s y=
      IntervalContinuousFlow.forward T W s y := by
    apply IntervalContinuousFlow.ac_trajectories_unique hT.le hU hA hC (by linarith)
      hSpeed hMod (hAC y)
      (IntervalContinuousFlow.contDiff_forward hT hU hA hC hRange hW hSpeed hMod y).contDiffOn.absolutelyContinuousOnInterval
      ((forward_zero hη.ne' hc0 hX0 y).trans
        (IntervalContinuousFlow.forward_zero hT hU hA hC hRange hW hSpeed hMod y).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hJet y s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hRange hW hSpeed hMod
        (Ioo_subset_Icc_self hs) y
  exact fun s hs y ↦ hEqual y s hs

end EulerLean.Euler.MovingAffineFlowIdentification
