/-
Actual cutoff-independent local existence for the coupled REAL centroid
and shape Galerkin system, source PDF85-86. A compact physical time/center
set supplies the exterior amplitude bound. A literal time clamp extends
only the auxiliary field. One positive horizon and moving radius are
chosen BEFORE every Fourier cutoff. Genuine Picard curves, actual first
contact confinement, and the proved radius compatibility give the SAME
physical coefficient trajectories and the ORIGINAL exterior field on
the whole closed horizon. No lifetime, centroid, speed, growth or future
confinement oracle is supplied. Analytic contour extraction and its
identification with the transported patch remain subsequent obligations.
-/
import EulerLean.Patch.WienerGalerkinConfinement

noncomputable section
namespace EulerLean.Patch.WienerGalerkinUniformExistence
open Set Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift
local notation "E" => Space ℤ

theorem exists_uniform_curves (ε : ℝ) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    ∃ T>0, η^2*T≤P ∧ ∃ v>0,
      (∀ t∈Icc (0:ℝ) T,1/16≤1/8-v*t ∧ 1/8-v*t≤1/8) ∧
      ∀ N : ℕ,∃ γ : ℝ → states N,
        γ 0=diskState N b ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
          ‖((γ t:State N).2:E)‖<1/64 ∧ ‖(γ t:State N).1-b‖<r ∧
          ‖lift (1/8-v*t) N ((γ t:State N).2:E)‖≤2000*A*η^2*t := by
  have hcenterS (c : Plane) (hc : c∈closedBall b r) : c∈S :=
    hballs c hc (mem_closedBall_self hR.le)
  obtain ⟨U₀,hU₀⟩ := (isCompact_Icc.prod (isCompact_closedBall b r)).exists_bound_of_continuousOn
    (hV.mono (fun p hp => ⟨hp.1,hcenterS _ hp.2⟩))
  let U := max U₀ 0
  have hU0 : 0≤U := le_max_right _ _
  have hU (t : ℝ) (ht : t∈Icc 0 P) (c : Plane) (hc : c∈closedBall b r) : ‖V t c‖≤U :=
    (hU₀ (t,c) ⟨ht,hc⟩).trans (le_max_left _ _)
  let δ := min (r/8) (1/1024:ℝ)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδsmall : 2*δ<1/64 := by have := min_le_right (r/8) (1/1024:ℝ); dsimp only [δ]; linarith
  have hδr : 2*δ<r := by have := min_le_left (r/8) (1/1024:ℝ); dsimp only [δ]; linarith
  let B := 2000*A*η^2
  let C := η^2*(U+2*A*η)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hC : 0≤C := by dsimp only [C]; positivity
  let v := 1+768*|ε|+3000*A*η^2
  have hv : 0<v := by dsimp only [v]; positivity
  let T := min (P/η^2) (min ((1/16:ℝ)/v) (δ/(4*(B+C+1))))
  have hT : 0<T := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hTP : η^2*T≤P := by
    have ht := min_le_left (P/η^2) (min ((1/16:ℝ)/v) (δ/(4*(B+C+1))))
    simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hη)).mp ht
  have hvT : v*T≤1/16 := by
    have ht : T≤(1/16:ℝ)/v := (min_le_right (P/η^2) _).trans (min_le_left ((1/16:ℝ)/v) _)
    have hh := (le_div_iff₀ hv).mp ht
    nlinarith only [hh]
  have hDT : (B+C+1)*T≤δ/4 := by
    have ht : T≤δ/(4*(B+C+1)) := (min_le_right (P/η^2) _).trans (min_le_right ((1/16:ℝ)/v) _)
    have hh := (le_div_iff₀ (by positivity : 0<4*(B+C+1))).mp ht
    nlinarith only [hh]
  have hBT : B*T≤δ/4 := (mul_le_mul_of_nonneg_right (by linarith : B≤B+C+1) hT.le).trans hDT
  have hCT : C*T≤δ/4 := (mul_le_mul_of_nonneg_right (by linarith : C≤B+C+1) hT.le).trans hDT
  have hρ (t : ℝ) (ht : t∈Icc (0:ℝ) T) : 1/16≤1/8-v*t ∧ 1/8-v*t≤1/8 := by
    have hh := mul_le_mul_of_nonneg_left ht.2 hv.le
    have hn := mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hvT,hn]
  let W := ClampedExteriorField.field P V
  have hW := ClampedExteriorField.continuousOn_field hP.le hV
  have hWballs (c : Plane) (hc : c∈ball b r) : closedBall c R⊆S := hballs c (ball_subset_closedBall hc)
  refine ⟨T,hT,hTP,v,hv,hρ,?_⟩
  intro N
  obtain ⟨γ,hγ₀,hγC,hγ⟩ := WienerGalerkinCutoffCurve.exists_cutoff_curve ε N hT.le hS hconv hW
    (fun t _ => ClampedExteriorField.differentiableOn_field hP.le hDV t)
    (fun t _ => ClampedExteriorField.divergence_field hP.le hdiv t)
    (fun t _ => ClampedExteriorField.curl_field hP.le hcurl t) hR hA0 hWballs
    (fun t _ => ClampedExteriorField.derivative_bound hP.le hA t) hη hηR (fun _ _ => mem_univ _)
    hδ hδsmall hδr
  have hconf := WienerGalerkinConfinement.actual_curve_confined ε N hT.le hS hconv hW
    (ClampedExteriorField.differentiableOn_field hP.le hDV)
    (ClampedExteriorField.divergence_field hP.le hdiv) (ClampedExteriorField.curl_field hP.le hcurl)
    hR hA0 hU0 hWballs (ClampedExteriorField.derivative_bound hP.le hA)
    (fun t c hc => hU _ (ClampedExteriorField.time_mem hP.le t) c (ball_subset_closedBall hc))
    hη hηR hδ hδsmall hδr hγ₀ hγC (fun t ht => (hγ t ht).2) hv.le
    (fun t ht => ⟨(by norm_num : (0:ℝ)≤1/16).trans (hρ t ht).1,(hρ t ht).2.trans (by norm_num)⟩)
    (by dsimp only [v]; nlinarith) hBT hCT
  refine ⟨γ,hγ₀,hγC,?_⟩
  intro t ht
  have hc := hconf t ht
  have hphys : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hTP⟩
  have heq : realField (by norm_num : (0:ℝ)≤0) η ε W N t (γ t)=
      realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t) := by
    apply congrArg (project N)
    apply Prod.ext
    · change η • RadialExteriorOperator.mean η (W (η^2*t)) (γ t:State N).1
          (graph (by norm_num : (0:ℝ)≤0) N ((γ t:State N).2:E))=_
      rw [show W (η^2*t)=V (η^2*t) from ClampedExteriorField.field_eq hphys V]
      rfl
    · apply Subtype.ext
      change shapeField (by norm_num : (0:ℝ)≤0) η ε (W (η^2*t)) N (γ t:State N).1 ((γ t:State N).2:E)=_
      rw [show W (η^2*t)=V (η^2*t) from ClampedExteriorField.field_eq hphys V]
      rfl
  have hdist := hc.1
  rw [dist_diskState] at hdist
  exact ⟨by rw [← heq]; exact hc.2.1,
    (le_max_right _ _).trans_lt (hdist.trans (by linarith only [hδsmall,hδ])),
    (le_max_left _ _).trans_lt (hdist.trans (by linarith only [hδr,hδ])),hc.2.2⟩

end EulerLean.Patch.WienerGalerkinUniformExistence
