import EulerLean.Patch.WienerGalerkinUniformExistence
import EulerLean.Patch.WienerGalerkinInitialCurve
import EulerLean.Patch.WienerGalerkinInitialProjection
import EulerLean.Patch.WienerGalerkinInitialConfinement
import EulerLean.Patch.WienerGalerkinStoppedGrowth

/-!
# Explicit finite restart horizons

The actual cutoff Picard construction and first-contact confinement give
finite Galerkin curves on a literal horizon depending only on the stated
strip, geometry, scale and a genuine exterior speed bound. In particular
this horizon is fixed before every small real initial graph and before
the Fourier cutoff. No qualitative lifetime is used as a uniform bound.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformRestartHorizon
open Set Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear
local notation "E" => Space ℤ

/-- Coarse strip speed used only to produce actual confined finite curves. -/
def coarseSpeed (ε A η : ℝ) : ℝ := 1+768*|ε|+3000*A*η^2

/-- An explicit positive horizon; no initial graph or center occurs here. -/
def coarseHorizon (ε κ P r A η U : ℝ) : ℝ :=
  min (P/η^2) (min ((κ/2)/coarseSpeed ε A η)
    (min (r/8) (1/1024:ℝ)/(8*(2000*A*η^2+η^2*(U+2*A*η)+1))))

/-- The actual real finite ODE is solved on this fixed horizon for every
small initial graph. The speed bound is genuine data on the center region. -/
theorem coarse_curves (ε : ℝ) {σ : ℝ} (hσ : 0<σ) (hσmax : σ≤1/4)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η U : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hU0 : 0≤U)
    (hU : ∀ t∈Icc 0 P,∀ c∈closedBall b r,‖V t c‖≤U)
    (hη : 0<η) (hηR : η≤R/4)
    (hInitialSmall : ‖g₀‖≤min (r/8) (1/1024:ℝ)/8) :
    let T := coarseHorizon ε σ P r A η U
    let v := coarseSpeed ε A η
    0<T ∧ η^2*T≤P ∧ 0<v ∧
      (∀ t∈Icc (0:ℝ) T,σ/2≤σ-v*t ∧ σ-v*t≤σ) ∧
      ∀ N : ℕ,∃ γ : ℝ → states N,
        γ 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hσ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hσ.le g₀ hReal) ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
          ‖((γ t:State N).2:E)‖<1/64 ∧ ‖(γ t:State N).1-b‖<r ∧
          ‖lift (σ-v*t) N ((γ t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t := by
  let δ := min (r/8) (1/1024:ℝ)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδsmall : 2*δ<1/64 := by have := min_le_right (r/8) (1/1024:ℝ); dsimp only [δ]; linarith
  have hδr : 2*δ<r := by have := min_le_left (r/8) (1/1024:ℝ); dsimp only [δ]; linarith
  let B := 2000*A*η^2
  let C := η^2*(U+2*A*η)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hC : 0≤C := by dsimp only [C]; positivity
  let v := coarseSpeed ε A η
  have hv : 0<v := by dsimp only [v,coarseSpeed]; positivity
  let T := min (P/η^2) (min ((σ/2)/v) (δ/(8*(B+C+1))))
  have hT : 0<T := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hTP : η^2*T≤P := by
    have ht := min_le_left (P/η^2) (min ((σ/2)/v) (δ/(8*(B+C+1))))
    simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hη)).mp ht
  have hvT : v*T≤σ/2 := by
    have ht : T≤(σ/2)/v := (min_le_right (P/η^2) _).trans (min_le_left ((σ/2)/v) _)
    have hh := (le_div_iff₀ hv).mp ht
    nlinarith only [hh]
  have hDT : (B+C+1)*T≤δ/8 := by
    have ht : T≤δ/(8*(B+C+1)) := (min_le_right (P/η^2) _).trans (min_le_right ((σ/2)/v) _)
    have hh := (le_div_iff₀ (by positivity : 0<8*(B+C+1))).mp ht
    nlinarith only [hh]
  have hBT : B*T≤δ/8 := (mul_le_mul_of_nonneg_right (by linarith : B≤B+C+1) hT.le).trans hDT
  have hCT : C*T≤δ/8 := (mul_le_mul_of_nonneg_right (by linarith : C≤B+C+1) hT.le).trans hDT
  have hρ (t : ℝ) (ht : t∈Icc (0:ℝ) T) : σ/2≤σ-v*t ∧ σ-v*t≤σ := by
    have hh := mul_le_mul_of_nonneg_left ht.2 hv.le
    have hn := mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hvT,hn]
  let W := ClampedExteriorField.field P V
  have hW := ClampedExteriorField.continuousOn_field hP.le hV
  have hWballs (c : Plane) (hc : c∈ball b r) : closedBall c R⊆S := hballs c (ball_subset_closedBall hc)
  refine ⟨hT,hTP,hv,hρ,?_⟩
  intro N
  let gBase := WienerRadiusRestriction.radiusOperator hσ.le 1 g₀
  have hgBase : ‖gBase‖≤δ := by
    have hh := WienerChartRadiusCompatibility.norm_radius_le hσ.le g₀
    have hd : ‖g₀‖≤δ/8 := hInitialSmall
    change ‖gBase‖≤‖g₀‖ at hh
    linarith only [hh,hd,hδ]
  have hBaseReal : WienerReality.reality gBase=gBase :=
    WienerChartRadiusCompatibility.preserves_reality hσ.le g₀ hReal
  obtain ⟨γ,hγ₀,hγC,_,hγ⟩ := WienerGalerkinInitialCurve.exists_projected_cutoff_curve ε N hT.le hS hconv hW
    (fun t _ => ClampedExteriorField.differentiableOn_field hP.le hDV t)
    (fun t _ => ClampedExteriorField.divergence_field hP.le hdiv t)
    (fun t _ => ClampedExteriorField.curl_field hP.le hcurl t) hR hA0 hWballs
    (fun t _ => ClampedExteriorField.derivative_bound hP.le hA t) hη hηR (fun _ _ => mem_univ _)
    hδ hδsmall hδr gBase hBaseReal hgBase
  have hcenter0 : (γ 0:State N).1=b := by rw [hγ₀]; rfl
  have hInitNorm : ‖lift σ N ((γ 0:State N).2:E)‖≤‖g₀‖ := by
    rw [hγ₀]
    exact WienerGalerkinInitialProjection.initial_norm_bound hσ.le N g₀
  have hShapeBudget : ‖lift σ N ((γ 0:State N).2:E)‖+2000*A*η^2*T≤δ/4 := by
    have hi : ‖g₀‖≤δ/8 := hInitialSmall
    change B*T≤δ/8 at hBT
    nlinarith only [hInitNorm,hi,hBT]
  have hconf := WienerGalerkinInitialConfinement.actual_curve_confined ε N hT.le hS hconv
    (ClampedExteriorField.differentiableOn_field hP.le hDV)
    (ClampedExteriorField.divergence_field hP.le hdiv) (ClampedExteriorField.curl_field hP.le hcurl)
    hR hA0 hU0 hWballs (ClampedExteriorField.derivative_bound hP.le hA)
    (fun t c hc => hU _ (ClampedExteriorField.time_mem hP.le t) c (ball_subset_closedBall hc))
    hη hηR hδ hδsmall hδr hcenter0 hγC (fun t ht => (hγ t ht).2) hv.le
    (fun t ht => ⟨(by linarith : (0:ℝ)≤σ/2).trans (hρ t ht).1,(hρ t ht).2.trans hσmax⟩)
    (by dsimp only [v,coarseSpeed]; nlinarith) hShapeBudget (by
      change C*T≤δ/4
      linarith only [hCT,hδ])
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
    (le_max_left _ _).trans_lt (hdist.trans (by linarith only [hδr,hδ])),
    hc.2.2.trans (add_le_add hInitNorm le_rfl)⟩

/-- The actual small strip slope, proportional to eta squared when the
threshold is. It is independent of the initial graph and Fourier cutoff. -/
def slowSpeed (ε A η eStop:ℝ):ℝ:=
  (3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop

/-- The fixed small-slope finite horizon, with every constraint explicit. -/
def slowHorizon (ε κ P r A η U eStop:ℝ):ℝ:=
  min (coarseHorizon ε κ P r A η U)
    (min ((κ/2)/slowSpeed ε A η eStop) (eStop/(8*(2000*A*η^2+eStop))))

/-- The same actual finite construction works on a fixed small-slope
horizon before every small real initial graph and every cutoff. -/
theorem slow_curves (ε:ℝ) {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) {P:ℝ} (hP:0<P)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S) {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV:∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv:∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl:∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η U eStop:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hballs:∀c∈closedBall b r,closedBall c R⊆S)
    (hA:∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hU0:0≤U) (hU:∀t∈Icc 0 P,∀c∈closedBall b r,‖V t c‖≤U)
    (hη:0<η) (hηR:η≤R/4) (hStop0:0<eStop)
    (hStopCap:eStop≤min (r/8) (1/1024:ℝ)) (hInitial:‖g₀‖≤eStop/8):
    let T:=slowHorizon ε κ P r A η U eStop
    let v:=slowSpeed ε A η eStop
    0<T ∧ η^2*T≤P ∧ 0<v ∧
      (∀t∈Icc (0:ℝ) T,κ/2≤κ-v*t ∧ κ-v*t≤κ) ∧
      ∀N:ℕ,∃γ:ℝ→states N,
        γ 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal) ∧
        ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
        ∀t∈Icc (0:ℝ) T,
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
          ‖((γ t:State N).2:E)‖<eStop ∧ ‖(γ t:State N).1-b‖<r ∧
          ‖lift (κ-v*t) N ((γ t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t ∧
          ‖lift (κ-v*t) N ((γ t:State N).2:E)‖<eStop:=by
  have hInitialOld:‖g₀‖≤min (r/8) (1/1024:ℝ)/8:=
    hInitial.trans (by linarith only [hStopCap])
  let T₀:=coarseHorizon ε κ P r A η U
  obtain ⟨hT₀,hTP₀,hv₀,hρ₀,hCurves⟩:=
    coarse_curves ε hκ hκmax g₀ hReal hP hS hconv hV hDV hdiv hcurl hr hR hA0
      hballs hA hU0 hU hη hηR hInitialOld
  choose γ hγ₀ hγC hγ using hCurves
  let B:ℝ:=2000*A*η^2
  have hB:0≤B:=by dsimp only [B]; positivity
  let v:ℝ:=slowSpeed ε A η eStop
  have hv:0<v:=by dsimp only [v,slowSpeed]; positivity
  let T:ℝ:=min T₀ (min ((κ/2)/v) (eStop/(8*(B+eStop))))
  have hT:0<T:=lt_min hT₀ (lt_min (by positivity) (by positivity))
  have hTT:T≤T₀:=min_le_left _ _
  have hVT:v*T≤κ/2:=by
    have hh:T≤(κ/2)/v:=(min_le_right T₀ _).trans (min_le_left _ _)
    have hm:=(le_div_iff₀ hv).mp hh
    nlinarith only [hm]
  have hBT:B*T≤eStop/8:=by
    have hh:T≤eStop/(8*(B+eStop)):=(min_le_right T₀ _).trans (min_le_right _ _)
    have hm:=(le_div_iff₀ (by positivity : (0:ℝ)<8*(B+eStop))).mp hh
    have hst:=mul_nonneg hStop0.le hT.le
    nlinarith only [hm,hst]
  have hStrip (t:ℝ) (ht:t∈Icc (0:ℝ) T):κ/2≤κ-v*t ∧ κ-v*t≤κ:=by
    have hh:=(mul_le_mul_of_nonneg_left ht.2 hv.le).trans hVT
    have hn:=mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hn]
  have ht₀ (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hTT⟩
  have hphys (t:ℝ) (ht:t∈Icc (0:ℝ) T):η^2*t∈Icc (0:ℝ) P:=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left (ht₀ t ht).2 (sq_nonneg η)).trans hTP₀⟩
  refine ⟨hT,(mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP₀,hv,hStrip,?_⟩
  intro N
  have hC:ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T):=(hγC N).mono (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2,hTT])
  have hcenter (t:ℝ) (ht:t∈Icc (0:ℝ) T):(γ N t:State N).1∈closedBall b r:=
    ball_subset_closedBall (mem_ball_iff_norm.mpr (hγ N t (ht₀ t ht)).2.2.1)
  have hi:‖lift κ N ((γ N 0:State N).2:E)‖≤‖g₀‖:=by
    rw [hγ₀ N]
    exact WienerGalerkinInitialProjection.initial_norm_bound hκ.le N g₀
  have hStop64:eStop≤1/64:=hStopCap.trans ((min_le_right _ _).trans (by norm_num))
  have hAbs:32768*|ε| *eStop+2000*A*η^2≤(2/3:ℝ)*v:=by
    change 32768*|ε| *eStop+B≤(2/3:ℝ)*v
    dsimp only [v,slowSpeed]
    change 32768*|ε| *eStop+2000*A*η^2≤_
    nlinarith only [hStop0]
  have hBudget:‖lift κ N ((γ N 0:State N).2:E)‖+2000*A*η^2*T<eStop:=by
    change ‖lift κ N ((γ N 0:State N).2:E)‖+B*T<eStop
    linarith only [hi,hInitial,hBT,hStop0]
  have hGrowth:=WienerGalerkinStoppedGrowth.actual_closed_growth ε N hT.le hC
    (fun t ht=>(hγ N t (ht₀ t ht)).1) hS (fun t ht=>hDV _ (hphys t ht))
    (fun t ht=>hdiv _ (hphys t ht)) (fun t ht=>hcurl _ (hphys t ht)) hR hA0 hη hηR
    (fun t ht=>hballs _ (hcenter t ht))
    (fun t ht x hx=>hA _ (hphys t ht) x (hballs _ (hcenter t ht) (sphere_subset_closedBall hx)))
    hv.le (fun t ht=>⟨(half_pos hκ).le.trans (hStrip t ht).1,(hStrip t ht).2.trans hκmax⟩)
    hStop64 hAbs hBudget
  refine ⟨γ N,hγ₀ N,(hγC N).mono (by
    intro t ht
    change t∈Ioo (-1:ℝ) (T+1) at ht
    constructor <;> linarith only [ht.1,ht.2,hTT]),?_⟩
  intro t ht
  have hm:=WienerChartRadiusCompatibility.norm_radius_le
    ((half_pos hκ).le.trans (hStrip t ht).1) (lift (κ-v*t) N ((γ N t:State N).2:E))
  rw [restriction_lift,projection_eq_of_range] at hm
  refine ⟨(hγ N t (ht₀ t ht)).1,hm.trans_lt (hGrowth.2 t ht).2,
    (hγ N t (ht₀ t ht)).2.2.1,?_,(hGrowth.2 t ht).2⟩
  exact (hGrowth.2 t ht).1.trans (by linarith only [hi])


end EulerLean.Patch.WienerUniformRestartHorizon
