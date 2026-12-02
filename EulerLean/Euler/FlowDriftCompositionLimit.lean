import EulerLean.Euler.AEMPComposition
import EulerLean.Euler.CurveFlowRealization
import EulerLean.Euler.BackwardFlowConvergence

/-!
# Actual local L1 drift composition along the constructed global trajectories

Every approximate map is an ACTUAL interval RLF. The already constructed whole
continuous-curve limit retains its actual common-label Lipschitz/initial data
and common-label uniform trajectory convergence. Actual bounded-displacement
limit calculus proves its MP property, while continuous time projection gives
genuine globally measurable approximate/limit maps. The real speed bound and
initial positions derive the SAME finite trajectory tube before composition.

Only joint AE-strong measurability of ORIGINAL fields is used. Local norm-error
integrability plus the actual n=phi(0) speed derives true local vector error
integrability and local L1 of the limiting field. No field measurability, local
integrability, path-tube or limiting MP oracle is supplied. The AE-field skew
pullback adapter then proves genuine composed-drift L1 convergence. Actual
Fubini is used only AFTER integrability to identify the given local error cost.

Outputs retain ORIGINAL approximate maps/fields on the physical slab, through
proved product-AE congruence from the clamped maps. This is the drift-composition
limit needed to pass the actual trajectory FTC. The limiting integral equation,
a.e. ODE and inverse identities still require their separate proof.
-/

noncomputable section
namespace EulerLean.Euler.FlowDriftCompositionLimit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem composition_tendsto {T U R:ℝ} (hT:0≤T) (hU:0≤U) (hR:0<R)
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
    Integrable (fun p:ℝ×Plane↦v p.1 (CurveFlowRealization.map hT Z p.1 p.2))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) R))) ∧
    (∀n,Integrable (fun p:ℝ×Plane↦un (φ n) p.1 (Xn (φ n) p.1 p.2)-
      v p.1 (CurveFlowRealization.map hT Z p.1 p.2))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) R)))) ∧
    Tendsto (fun n↦∫p:ℝ×Plane,‖un (φ n) p.1 (Xn (φ n) p.1 p.2)-
      v p.1 (CurveFlowRealization.map hT Z p.1 p.2)‖
      ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) R)))) atTop (𝓝 0) := by
  let μ:Measure ℝ:=volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let S:ℝ:=R+U*T+1
  have hS:0<S:=by dsimp only [S]; positivity
  have : IsFiniteMeasure (volume.restrict (ball (0:Plane) S)):=isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let A (n:ℕ):ℝ→Plane→Plane:=IntervalLogarithmicFlowEstimate.clampedMap hT (Xn (φ n))
  let B:ℝ→Plane→Plane:=CurveFlowRealization.map hT Z
  have hAm (n:ℕ):Measurable (Function.uncurry (A n)):=
    IntervalLogarithmicFlowEstimate.measurable_clampedMap hT (hfn (φ n)).measurable
  have hBm:Measurable (Function.uncurry B):=CurveFlowRealization.measurable hT hZm
  have hAMP (n:ℕ):∀ᵐ t ∂μ,MeasurePreserving (A n t) volume volume:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have he:A n t=Xn (φ n) t:=funext (IntervalLogarithmicFlowEstimate.clampedMap_eq hT _ ht)
    rw [he]
    exact ((hfn (φ n)).inverse_at t ht).measurePreserving
  have hBMP:∀ᵐ t ∂μ,MeasurePreserving (B t) volume volume:=
    Eventually.of_forall (CurveFlowRealization.measurePreserving hT hU hfn hspeed hZm hconv)
  have hAd (n:ℕ):∀ᵐ x ∂volume,∀t:ℝ,‖A n t x-x‖≤U*T:=by
    filter_upwards [IntervalLogarithmicFlowEstimate.displacement_of_spacetime_bound hT hU
      (hfn (φ n)) (hspeed (φ n))] with x hx t
    let s:Icc (0:ℝ) T:=projIcc 0 T hT t
    exact (hx s s.property).trans (mul_le_mul_of_nonneg_left s.property.2 hU)
  have hBd:∀ᵐ x ∂volume,∀t:ℝ,‖B t x-x‖≤U*T:=CurveFlowRealization.displacement hT hU hZ
  have hAt (n:ℕ):∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),A n p.1 p.2∈ball (0:Plane) S:=by
    apply FlowPathCosts.ae_tube_of_displacement (U:=U*T) (by dsimp only [S]; linarith)
    exact ((quasiMeasurePreserving_snd (μ:=μ) (ν:=(volume:Measure Plane))).ae (hAd n)).mono (fun p hp↦hp p.1)
  have hBt:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),B p.1 p.2∈ball (0:Plane) S:=by
    apply FlowPathCosts.ae_tube_of_displacement (U:=U*T) (by dsimp only [S]; linarith)
    exact ((quasiMeasurePreserving_snd (μ:=μ) (ν:=(volume:Measure Plane))).ae hBd).mono (fun p hp↦hp p.1)
  have hpoint:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),
      Tendsto (fun n↦A n p.1 p.2) atTop (𝓝 (B p.1 p.2)):=by
    have hl:=hconv.filter_mono (ae_mono (Measure.restrict_le_self:volume.restrict (ball (0:Plane) R)≤volume))
    filter_upwards [(quasiMeasurePreserving_snd (μ:=μ) (ν:=volume.restrict (ball (0:Plane) R))).ae hl] with p hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hp ε hε] with n hn
    simpa only [A,B,IntervalLogarithmicFlowEstimate.clampedMap,CurveFlowRealization.map,dist_eq_norm]
      using hn (projIcc 0 T hT p.1)
  have hle:μ.prod (volume.restrict (ball (0:Plane) S))≤μ.prod volume:=Measure.prod_mono le_rfl Measure.restrict_le_self
  have hE (n:ℕ):Integrable (fun p:ℝ×Plane↦un (φ n) p.1 p.2-v p.1 p.2)
      (μ.prod (volume.restrict (ball (0:Plane) S))):=
    (integrable_norm_iff (((hum (φ n)).sub hvm).mono_measure hle)).mp (hlocal S hS (φ n))
  have hUn:Integrable (Function.uncurry (un (φ 0))) (μ.prod (volume.restrict (ball (0:Plane) S))):=
    memLp_one_iff_integrable.mp (MemLp.of_bound ((hum (φ 0)).mono_measure hle) U
      ((hspeed (φ 0)).filter_mono (ae_mono hle)))
  have hv:Integrable (Function.uncurry v) (μ.prod (volume.restrict (ball (0:Plane) S))):=
    (hUn.sub (hE 0)).congr (Eventually.of_forall (fun p↦sub_sub_cancel _ _))
  have hError:Tendsto (fun n↦∫p:ℝ×Plane,‖un (φ n) p.1 p.2-v p.1 p.2‖
      ∂μ.prod (volume.restrict (ball (0:Plane) S))) atTop (𝓝 0):=by
    have he (n:ℕ):(∫p:ℝ×Plane,‖un (φ n) p.1 p.2-v p.1 p.2‖
        ∂μ.prod (volume.restrict (ball (0:Plane) S)))=BackwardFlowConvergence.localError T S (un (φ n)) v:=
      integral_prod _ (hE n).norm
    exact ((herror S hS).comp hφ.tendsto_atTop).congr' (Eventually.of_forall (fun n↦(he n).symm))
  obtain ⟨hI,hlim⟩:=AEMPComposition.varying_composition_tendsto hAm hBm hAMP hBMP R S hv hE hError hAt hBt hpoint
  have hEq (n:ℕ):(fun p:ℝ×Plane↦un (φ n) p.1 (A n p.1 p.2)-v p.1 (B p.1 p.2))=ᵐ[
      μ.prod (volume.restrict (ball (0:Plane) R))]
      (fun p↦un (φ n) p.1 (Xn (φ n) p.1 p.2)-v p.1 (B p.1 p.2)):=by
    filter_upwards [(quasiMeasurePreserving_fst (μ:=μ) (ν:=volume.restrict (ball (0:Plane) R))).ae
      (ae_restrict_mem measurableSet_Icc)] with p hp
    rw [show A n p.1 p.2=Xn (φ n) p.1 p.2 from IntervalLogarithmicFlowEstimate.clampedMap_eq hT _ hp _]
  refine ⟨(AEMPComposition.integrable_pullback hBm hBMP R S hv hBt).1,
    fun n↦(hI n).congr (hEq n),?_⟩
  exact hlim.congr' (Eventually.of_forall (fun n↦integral_congr_ae ((hEq n).fun_comp (fun z:Plane↦‖z‖))))

end EulerLean.Euler.FlowDriftCompositionLimit
