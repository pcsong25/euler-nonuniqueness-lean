import EulerLean.Patch.WienerGalerkinUniformExistence
import EulerLean.Patch.WienerGalerkinInitialCurve
import EulerLean.Patch.WienerGalerkinInitialProjection
import EulerLean.Patch.WienerGalerkinInitialConfinement

/-!
# A common finite Galerkin horizon for nonzero analytic initial graphs

Source PDF86--87, the local analytic restart prerequisite. An arbitrary
positive initial radius sigma and a genuine real initial Wiener state
replace the disk and the fixed initial radius. One positive horizon and
shrinking radius are chosen from the actual exterior data and initial
norm BEFORE all cutoffs. Initial projections preserve literal physical
coefficients and have uniform initial weighted norms. Genuine cutoff
Picard paths and nonzero-initial confinement prove the ORIGINAL coupled
ODE on that common closed horizon, with the same exterior field.
The finite initial state is the real HIGH projection; recovery of the
entire initial graph uses its high condition and InitialProjection.

No future confinement, trajectory, local lifetime or energy inequality
is assumed. The initial smallness is an explicit analytic-data guard.
This constructs finite curves only; a radius-parametric infinite limit,
matching an earlier contour on overlap, and the full source-uniform
continuation argument remain separate. No frozen/private proof is changed.
-/

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialUniformExistence
open Set Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift
local notation "E" => Space ℤ

theorem exists_uniform_curves (ε : ℝ) {σ : ℝ} (hσ : 0<σ) (hσmax : σ≤1/4)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    (hInitialSmall : ‖g₀‖≤min (r/8) (1/1024:ℝ)/8) :
    ∃ T>0, η^2*T≤P ∧ ∃ v>0,
      (∀ t∈Icc (0:ℝ) T,σ/2≤σ-v*t ∧ σ-v*t≤σ) ∧
      ∀ N : ℕ,∃ γ : ℝ → states N,
        γ 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hσ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hσ.le g₀ hReal) ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
          ‖((γ t:State N).2:E)‖<1/64 ∧ ‖(γ t:State N).1-b‖<r ∧
          ‖lift (σ-v*t) N ((γ t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t := by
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
  refine ⟨T,hT,hTP,v,hv,hρ,?_⟩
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
    (by dsimp only [v]; nlinarith) hShapeBudget (by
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

end EulerLean.Patch.WienerGalerkinInitialUniformExistence
