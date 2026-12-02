import EulerLean.Euler.FlowDriftCompositionLimit
import EulerLean.Euler.PlanarACIntegralEquation
import EulerLean.Foundation.JointL1TimeSubsequence
import EulerLean.Foundation.PrefixIntegralLimit

/-!
# Actual common-label trajectory FTC and ODE for the SAME curve limit

Every finite map is a genuine original-interval RLF. The actual local drift
composition theorem discharges the limiting map's MP/tube/local-integrability
criteria and proves joint L1 convergence. Genuine product integrability and
Fubini are established before extracting a subsequence whose temporal L1
errors tend to zero on ONE label set. The finite AC trajectory FTC then passes
to the SAME chosen continuous-curve limit at EVERY closed time.

The temporal subsequence is only a proof device on each finite label ball.
The limiting curve map never changes. A countable intersection over expanding
balls gives ONE global conull label set before ALL times, genuine limiting
rate integrability and the exact integral equation. True common Lipschitz
control supplies AC/initial data; primary integral FTC supplies the a.e. ODE.
No limiting ODE, inverse, global drift L1 or section integrability is assumed.
-/

noncomputable section
namespace EulerLean.Euler.FlowCurveODELimit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem trajectories {T U:ℝ} (hT:0≤T) (hU:0≤U)
    {un:ℕ→ℝ→Plane→Plane} {v:ℝ→Plane→Plane} {Xn Yn:ℕ→ℝ→Plane→Plane}
    (hfn:∀n,Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    (hum:∀n,AEStronglyMeasurable (Function.uncurry (un n))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hvm:AEStronglyMeasurable (Function.uncurry v)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hspeed:∀n,∀ᵐ p ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume),‖un n p.1 p.2‖≤U)
    {Z:Plane→C(Icc (0:ℝ) T,Plane)} (hZm:StronglyMeasurable Z)
    (hZ:∀ᵐ x ∂volume,LipschitzWith U.toNNReal (Z x) ∧ Z x ⟨0,⟨le_rfl,hT⟩⟩=x)
    {φ:ℕ→ℕ} (hφ:StrictMono φ)
    (hconv:∀ᵐ x ∂volume,∀ε>0,∀ᶠ n in atTop,∀t:Icc (0:ℝ) T,‖Xn (φ n) t x-Z x t‖<ε)
    (hlocal:∀S>0,∀n,Integrable (fun p:ℝ×Plane↦‖un n p.1 p.2-v p.1 p.2‖)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) S))))
    (herror:∀S>0,Tendsto (fun n↦BackwardFlowConvergence.localError T S (un n) v) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume,
      AbsolutelyContinuousOnInterval (fun t↦CurveFlowRealization.map hT Z t x) 0 T ∧
      CurveFlowRealization.map hT Z 0 x=x ∧
      Integrable (fun t↦v t (CurveFlowRealization.map hT Z t x))
        ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀t∈Icc 0 T,CurveFlowRealization.map hT Z t x=x+
        ∫s in 0..t,v s (CurveFlowRealization.map hT Z s x)) ∧
      ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (fun s↦CurveFlowRealization.map hT Z s x)
          (v t (CurveFlowRealization.map hT Z t x)) t := by
  let B:ℝ→Plane→Plane:=CurveFlowRealization.map hT Z
  let μ:Measure ℝ:=(volume:Measure ℝ).restrict (Icc 0 T)
  have hball (R:ℝ) (hR:0<R):∀ᵐ x ∂(volume.restrict (ball (0:Plane) R)),
      Integrable (fun t↦v t (B t x)) μ ∧
      ∀t∈Icc 0 T,B t x=x+∫s in 0..t,v s (B s x) := by
    let ν:Measure Plane:=volume.restrict (ball (0:Plane) R)
    obtain ⟨hV,hE,hEzero⟩:=FlowDriftCompositionLimit.composition_tendsto hT hU hR
      hfn hum hvm hspeed hZm hZ hφ hconv hlocal herror
    let F (n:ℕ) (p:ℝ×Plane):Plane:=un (φ n) p.1 (Xn (φ n) p.1 p.2)-v p.1 (B p.1 p.2)
    obtain ⟨ψ,hψ,hψlim⟩:=JointL1TimeSubsequence.exists_subsequence (F:=F) hE hEzero
    have heI:∀ᵐ x ∂ν,∀n,Integrable (fun t↦F n (t,x)) μ:=
      ae_all_iff.mpr (fun n↦(hE n).prod_left_ae)
    have happ:∀ᵐ x ∂ν,∀n,
        AbsolutelyContinuousOnInterval (fun t↦Xn (φ n) t x) 0 T ∧ Xn (φ n) 0 x=x ∧
        ∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 T)),
          HasDerivAt (fun s↦Xn (φ n) s x) (un (φ n) t (Xn (φ n) t x)) t:=
      (ae_all_iff.mpr (fun n↦(hfn (φ n)).trajectories)).filter_mono
        (ae_mono (Measure.restrict_le_self:ν≤volume))
    have hc:=hconv.filter_mono (ae_mono (Measure.restrict_le_self:ν≤volume))
    filter_upwards [hV.prod_left_ae,heI,happ,hc,hψlim] with x hv he ha hx hxl
    have hrate (n:ℕ):Integrable (fun t↦un (φ n) t (Xn (φ n) t x)) μ:=
      ((he n).add hv).congr (Eventually.of_forall (fun t↦sub_add_cancel _ _))
    have hFTC (n:ℕ):∀t∈Icc 0 T,Xn (φ n) t x=x+∫s in 0..t,un (φ n) s (Xn (φ n) s x):=by
      simpa only [(ha n).2.1] using
        PlanarACIntegralEquation.eq_integral hT (ha n).1 (hrate n) (ha n).2.2
    refine ⟨hv,?_⟩
    intro t ht
    have hpoint:Tendsto (fun n↦Xn (φ n) t x) atTop (𝓝 (B t x)):=by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hx ε hε] with n hn
      simpa only [B,CurveFlowRealization.map_eq hT Z ht,dist_eq_norm] using hn ⟨t,ht⟩
    have hi:Tendsto (fun n↦∫s in 0..t,un (φ (ψ n)) s (Xn (φ (ψ n)) s x))
        atTop (𝓝 (∫s in 0..t,v s (B s x))):=
      PrefixIntegralLimit.integral_tendsto hT (fun n↦hrate (ψ n)) hv hxl ht
    have hi':Tendsto (fun n↦Xn (φ (ψ n)) t x) atTop (𝓝 (x+∫s in 0..t,v s (B s x))):=
      (tendsto_const_nhds.add hi).congr' (Eventually.of_forall (fun n↦(hFTC (ψ n) t ht).symm))
    exact tendsto_nhds_unique (hpoint.comp hψ.tendsto_atTop) hi'
  have hall:∀ᵐ x ∂volume,∀k:ℕ,x∈ball (0:Plane) (k+1:ℝ)→
      Integrable (fun t↦v t (B t x)) μ ∧
      ∀t∈Icc 0 T,B t x=x+∫s in 0..t,v s (B s x):=
    ae_all_iff.mpr (fun k↦(ae_restrict_iff' measurableSet_ball).mp (hball (k+1) (by positivity)))
  filter_upwards [hall,CurveFlowRealization.trajectories hT hZ] with x hx ht
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
  have hmem:x∈ball (0:Plane) (k+1:ℝ):=by
    rw [mem_ball,dist_zero_right]
    exact hk.trans (by linarith)
  obtain ⟨hI,hFTC⟩:=hx k hmem
  refine ⟨ht.1,ht.2,hI,hFTC,?_⟩
  apply PlanarACIntegralEquation.ae_hasDerivAt_of_eq_integral hT hI
  simpa only [ht.2] using hFTC

end EulerLean.Euler.FlowCurveODELimit
