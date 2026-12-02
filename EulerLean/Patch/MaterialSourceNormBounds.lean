import EulerLean.Foundation.CompactBallEssentialNorm
import EulerLean.Patch.SourceExteriorNormRegularity

/-!
# Literal source material norms bound the original closed tube

Source PDF26 (3.15). The spatial norm is the genuine open-ball L-infinity
norm of the original spatial Jacobian. The material norm uses the actual
joint Jacobian derivative in direction (1, deriv b t), with the original
globally defined center path retained. Smoothness on an open neighborhood
of the SAME closed ball proves both slices continuous and their raw norms
finite BEFORE conversion to real norms and pointwise estimates.

No time regularity of b, assigned jet, boundedness/finiteness certificate,
shrunken tube or provisional-carrier refinement is supplied. The literal
timewise sum bound is the pointwise formulation of the source supremum.
-/

noncomputable section
namespace EulerLean.Patch.MaterialSourceNormBounds
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal Topology

def spatialNorm (r:ℝ) (b:ℝ→Plane) (V:ℝ→Plane→Plane) (t:ℝ):ℝ:=
  (eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r))).toReal

def materialNorm (r:ℝ) (b:ℝ→Plane) (V:ℝ→Plane→Plane) (t:ℝ):ℝ:=
  (eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
    ((volume:Measure Plane).restrict (Metric.ball (b t) r))).toReal

theorem slice_properties {r t:ℝ} (hr:0<r) {b:ℝ→Plane} {V:ℝ→Plane→Plane}
    {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hBall:∀x∈Metric.closedBall (b t) r,(t,x)∈U):
    MemLp (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      MemLp (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      ∀x∈Metric.closedBall (b t) r,
        ‖fderiv ℝ (V t) x‖≤spatialNorm r b V t ∧
        ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤materialNorm r b V t:=by
  have hJ:=SourceExteriorNormRegularity.contDiffOn_spatialJacobian hU hV
  have hDJ:=(contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hJ
  have hp:ContinuousOn (fun x:Plane=>(t,x)) (Metric.closedBall (b t) r):=
    continuousOn_const.prodMk continuousOn_id
  have hJC:ContinuousOn (fderiv ℝ (V t)) (Metric.closedBall (b t) r):=
    hJ.continuousOn.comp hp hBall
  have hMC:ContinuousOn (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x))
      (Metric.closedBall (b t) r):=
    (hDJ.2.continuousOn.comp hp hBall).clm_apply continuousOn_const
  have hJI:=CompactBallEssentialNorm.memLp_top_ball hr hJC
  have hMI:=CompactBallEssentialNorm.memLp_top_ball hr hMC
  refine ⟨hJI,hMI,?_⟩
  intro x hx
  constructor
  · rw [spatialNorm,CompactBallEssentialNorm.toReal_eLpNorm_top_ball_eq hr hJC]
    exact NNReal.coe_le_coe.mpr (CompactBallEssentialNorm.nnnorm_le_closedBallNorm hJC hx)
  · rw [materialNorm,CompactBallEssentialNorm.toReal_eLpNorm_top_ball_eq hr hMC]
    exact NNReal.coe_le_coe.mpr (CompactBallEssentialNorm.nnnorm_le_closedBallNorm hMC hx)

theorem source_bounds {r T M:ℝ} (hr:0<r) {b:ℝ→Plane} {V:ℝ→Plane→Plane}
    {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hTube:∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (b t) r,(t,x)∈U)
    (hBound:∀t∈Icc (0:ℝ) T,spatialNorm r b V t+materialNorm r b V t≤M):
    ∀t∈Icc (0:ℝ) T,
      MemLp (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      MemLp (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      ∀x∈Metric.closedBall (b t) r,
        ‖fderiv ℝ (V t) x‖≤M ∧ ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤M:=by
  intro t ht
  have hProp:=slice_properties hr hU hV (hTube t ht)
  refine ⟨hProp.1,hProp.2.1,?_⟩
  intro x hx
  have hA:0≤spatialNorm r b V t:=ENNReal.toReal_nonneg
  have hB:0≤materialNorm r b V t:=ENNReal.toReal_nonneg
  have hh:=hProp.2.2 x hx
  exact ⟨hh.1.trans (by linarith only [hBound t ht,hB]),
    hh.2.trans (by linarith only [hBound t ht,hA])⟩

/-- A raw extended supremum is a finite source certificate without an
assumed real-supremum boundedness or a totalized-norm shortcut. -/
theorem source_bounds_of_iSup {r T M:ℝ} (hr:0<r) (hM:0≤M)
    {b:ℝ→Plane} {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hTube:∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (b t) r,(t,x)∈U)
    (hBound:(⨆t:Icc (0:ℝ) T,
      eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r))+
        eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
          ((volume:Measure Plane).restrict (Metric.ball (b t) r)))≤ENNReal.ofReal M):
    ∀t∈Icc (0:ℝ) T,
      MemLp (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      MemLp (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (b t) r)) ∧
      ∀x∈Metric.closedBall (b t) r,
        ‖fderiv ℝ (V t) x‖≤M ∧ ‖materialJacobian (Function.uncurry V) (deriv b t) (t,x)‖≤M:=by
  apply source_bounds hr hU hV hTube
  intro t ht
  have hProp:=slice_properties hr hU hV (hTube t ht)
  have hRaw:(eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict (Metric.ball (b t) r)))+
      eLpNorm (fun x=>materialJacobian (Function.uncurry V) (deriv b t) (t,x)) ⊤
        ((volume:Measure Plane).restrict (Metric.ball (b t) r))≤ENNReal.ofReal M:=
    (le_iSup_of_le (⟨t,ht⟩:Icc (0:ℝ) T) le_rfl).trans hBound
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
  rw [ENNReal.toReal_add hProp.1.eLpNorm_ne_top hProp.2.1.eLpNorm_ne_top,
    ENNReal.toReal_ofReal hM] at hh
  exact hh

end EulerLean.Patch.MaterialSourceNormBounds
