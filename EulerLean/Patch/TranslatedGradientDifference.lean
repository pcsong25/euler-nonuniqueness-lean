/-
The literal instantaneous translated gradient-difference norm in source
PDF86--88. Actual original joint-smooth fields and merely continuous
center paths give a jointly continuous operator field on the fixed compact
offset ball. The primary open-essential/closed-maximum identity proves
finite top membership BEFORE the real norm is identified. Compact maximum
continuity then derives genuine time integrability and EVERY-point bounds,
including the observer sphere, without a derivative of the field difference.
No comparison law, material derivative, centroid equation or flow is input.
-/
import EulerLean.Patch.SourceExteriorNormRegularity
import EulerLean.Foundation.CompactBallEssentialNorm

noncomputable section
namespace EulerLean.Patch.TranslatedGradientDifference
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped Topology

def field (V W:ℝ→Plane→Plane) (b c:ℝ→Plane) (t:ℝ) (z:Plane):Plane→L[ℝ]Plane:=
  fderiv ℝ (V t) (b t+z)-fderiv ℝ (W t) (c t+z)

def norm (R:ℝ) (V W:ℝ→Plane→Plane) (b c:ℝ→Plane) (t:ℝ):ℝ:=
  (eLpNorm (field V W b c t) ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R))).toReal

theorem joint_continuous {T R:ℝ} {V W:ℝ→Plane→Plane} {b c:ℝ→Plane}
    (hb:ContinuousOn b (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    {U S:Set (ℝ×Plane)} (hU:IsOpen U) (hS:IsOpen S)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hW:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry W) S)
    (hTubeV:∀t∈Icc (0:ℝ) T,∀z∈Metric.closedBall (0:Plane) R,(t,b t+z)∈U)
    (hTubeW:∀t∈Icc (0:ℝ) T,∀z∈Metric.closedBall (0:Plane) R,(t,c t+z)∈S):
    Continuous (fun p:Icc (0:ℝ) T × Metric.closedBall (0:Plane) R=>field V W b c p.1 p.2):=by
  have hbC:=continuousOn_iff_continuous_domRestrict.mp hb
  have hcC:=continuousOn_iff_continuous_domRestrict.mp hc
  have hpV:Continuous (fun p:Icc (0:ℝ) T × Metric.closedBall (0:Plane) R=>(
      (p.1:ℝ),b p.1+p.2)):=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hbC.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hpW:Continuous (fun p:Icc (0:ℝ) T × Metric.closedBall (0:Plane) R=>(
      (p.1:ℝ),c p.1+p.2)):=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hcC.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hJV:=SourceExteriorNormRegularity.contDiffOn_spatialJacobian hU hV
  have hJW:=SourceExteriorNormRegularity.contDiffOn_spatialJacobian hS hW
  exact (hJV.continuousOn.comp_continuous hpV (fun p=>hTubeV p.1 p.1.property p.2 p.2.property)).sub
    (hJW.continuousOn.comp_continuous hpW (fun p=>hTubeW p.1 p.1.property p.2 p.2.property))

theorem properties {T R:ℝ} (hT:0≤T) (hR:0<R) {V W:ℝ→Plane→Plane} {b c:ℝ→Plane}
    (hb:ContinuousOn b (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    {U S:Set (ℝ×Plane)} (hU:IsOpen U) (hS:IsOpen S)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hW:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry W) S)
    (hTubeV:∀t∈Icc (0:ℝ) T,∀z∈Metric.closedBall (0:Plane) R,(t,b t+z)∈U)
    (hTubeW:∀t∈Icc (0:ℝ) T,∀z∈Metric.closedBall (0:Plane) R,(t,c t+z)∈S):
    (∀t∈Icc (0:ℝ) T,MemLp (field V W b c t) ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R)) ∧
      ∀z∈Metric.closedBall (0:Plane) R,‖field V W b c t z‖≤norm R V W b c t) ∧
      ContinuousOn (norm R V W b c) (Icc 0 T) ∧ IntervalIntegrable (norm R V W b c) volume 0 T:=by
  have hJoint:=joint_continuous hb hc hU hS hV hW hTubeV hTubeW
  have hSlice (t:ℝ) (ht:t∈Icc (0:ℝ) T):ContinuousOn (field V W b c t) (Metric.closedBall (0:Plane) R):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hJoint.comp (continuous_const.prodMk continuous_id : Continuous
      (fun z:Metric.closedBall (0:Plane) R=>(⟨t,ht⟩,z)))
  have hFinite (t:ℝ) (ht:t∈Icc (0:ℝ) T):MemLp (field V W b c t) ⊤
      ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R)):=
    CompactBallEssentialNorm.memLp_top_ball hR (hSlice t ht)
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) T):norm R V W b c t=
      CompactBallEssentialNorm.closedBallNorm (0:Plane) R (field V W b c t):=
    CompactBallEssentialNorm.toReal_eLpNorm_top_ball_eq hR (hSlice t ht)
  have hCompactC:Continuous (fun t:Icc (0:ℝ) T=>
      (CompactBallEssentialNorm.closedBallNorm (0:Plane) R (field V W b c t):ℝ)):=by
    have hh:Continuous (fun t:Icc (0:ℝ) T=>sSup (Set.range
        (fun z:Metric.closedBall (0:Plane) R=>‖field V W b c t z‖₊))):=by
      simpa only [image_univ] using
        (isCompact_univ : IsCompact (Set.univ : Set (Metric.closedBall (0:Plane) R))).continuous_sSup hJoint.nnnorm
    exact NNReal.continuous_coe.comp hh
  have hNormC:ContinuousOn (norm R V W b c) (Icc 0 T):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hCompactC.congr (fun t=>(hEq t t.property).symm)
  refine ⟨?_,hNormC,hNormC.intervalIntegrable_of_Icc hT⟩
  intro t ht
  refine ⟨hFinite t ht,?_⟩
  intro z hz
  rw [hEq t ht]
  exact NNReal.coe_le_coe.mpr (CompactBallEssentialNorm.nnnorm_le_closedBallNorm (hSlice t ht) hz)

end EulerLean.Patch.TranslatedGradientDifference
