/-
Actual C1 regularity of the SAME finite real Galerkin trajectories,
source PDF86. Primary joint continuity from actual spatial Lipschitzness
and time continuity makes the actual ODE derivative continuous. The
coefficient derivatives and moving-radius criteria are consequently
available without an assigned time-regularity certificate. This remains
a local finite-dimensional construction, not a uniform lifespan or contour
limit. The real state restriction is retained throughout.
-/
import EulerLean.Patch.WienerGalerkinLocalExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace EulerLean.Patch.WienerGalerkinCurveRegularity
open Set Filter Metric Euler WienerRealGalerkinState WienerCoupledGalerkin
open scoped Topology NNReal ContDiff

theorem contDiffOn_of_actual_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {J : Set ℝ} {D : Set E} (hJ : IsOpen J)
    {K : ℝ≥0} (hLip : ∀ t∈J,LipschitzOnWith K (F t) D)
    (hC : ∀ x∈D,ContinuousOn (fun t => F t x) J)
    {γ : ℝ → E} (hγD : ∀ t∈J,γ t∈D)
    (hγ : ∀ t∈J,HasDerivAt γ (F t (γ t)) t) : ContDiffOn ℝ 1 γ J := by
  have hd : DifferentiableOn ℝ γ J := fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt
  have hF := continuousOn_prod_of_continuousOn_lipschitzOnWith' (Function.uncurry F) K hLip hC
  have hc : ContinuousOn (fun t => F t (γ t)) J :=
    hF.comp (continuousOn_id.prodMk hd.continuousOn) (fun t ht => ⟨ht,hγD t ht⟩)
  have hdc : ContinuousOn (deriv γ) J := hc.congr (fun t ht => (hγ t ht).deriv)
  rw [show (1:ℕ∞ω)=0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen hJ]
  exact ⟨hd,by simp,contDiffOn_zero.mpr hdc⟩


theorem exists_local_coupled_c1_curve {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ)
    {I J : Set ℝ} (hJ : IsOpen J) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    {V : ℝ → Plane → Plane} (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    (hDV : ∀ t∈I,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈I,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈I,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t∈I,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hclock : ∀ ζ∈J,η^2*ζ∈I)
    {ζ₀ : ℝ} (hζ₀ : ζ₀∈J) (a₀ : states N)
    (ha₀ : ‖((a₀:State N).2:WeightedWienerSpace.Space ℤ)‖<1/64)
    (hb₀ : (a₀:State N).1∈ball b r) :
    ∃ e : ℝ, 0<e ∧ ∃ γ : ℝ → states N, γ ζ₀=a₀ ∧
      ContDiffOn ℝ 1 γ (Ioo (ζ₀-e) (ζ₀+e)) ∧
      ∀ ζ∈Ioo (ζ₀-e) (ζ₀+e), ζ∈J ∧ γ ζ∈neighborhood N b r ∧
        HasDerivAt γ (realField hρ η ε V N ζ (γ ζ)) ζ ∧
        HasDerivAt (fun t => (γ t:State N)) (field hρ η ε V N ζ (γ ζ)) ζ := by
  let K : ℝ≥0 := ⟨WienerExteriorGalerkinLipschitz.jointConstant ρ ε A η N,
    WienerExteriorGalerkinLipschitz.jointConstant_nonneg ρ ε hA0 hη.le N⟩
  have hL (ζ : ℝ) (hζ : ζ∈J) : LipschitzOnWith K (realField hρ η ε V N ζ) (neighborhood N b r) :=
    lipschitzOn_realField hρ ε N hS hconv hA0 (hDV _ (hclock ζ hζ))
      (hdiv _ (hclock ζ hζ)) (hcurl _ (hclock ζ hζ)) hR hballs (hA _ (hclock ζ hζ)) hη hηR
  have hC (a : states N) (ha : a∈neighborhood N b r) :
      ContinuousOn (fun ζ => realField hρ η ε V N ζ a) J :=
    continuousOn_realField_at_state hV hρ ε N a ha.1.le (hballs _ ha.2) hη hηR hclock
  obtain ⟨e,he,γ,hγ₀,hγ⟩ := @WienerGalerkinLocalExistence.exists_local_curve (states N) (states N).normedAddCommGroup
    (states N).normedSpace (completeSpace_states N) (realField hρ η ε V N) J (neighborhood N b r)
    hJ (isOpen_neighborhood N b r) K hL hC ζ₀ hζ₀ a₀
      (show a₀∈neighborhood N b r from ⟨ha₀,hb₀⟩)
  have hc1 : ContDiffOn ℝ 1 γ (Ioo (ζ₀-e) (ζ₀+e)) := by
    apply @contDiffOn_of_actual_ode (states N) (states N).normedAddCommGroup (states N).normedSpace
      (realField hρ η ε V N) (Ioo (ζ₀-e) (ζ₀+e)) (neighborhood N b r) isOpen_Ioo K
    · exact fun t ht => hL t (hγ t ht).1
    · exact fun a ha => (hC a ha).mono (fun t ht => (hγ t ht).1)
    · exact fun t ht => (hγ t ht).2.1
    · exact fun t ht => (hγ t ht).2.2
  refine ⟨e,he,γ,hγ₀,hc1,?_⟩
  intro ζ hζ
  have hh := hγ ζ hζ
  refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
  have hd := @HasFDerivAt.comp_hasDerivAt ℝ _ (states N) (states N).normedAddCommGroup
    (states N).normedSpace (State N) inferInstance inferInstance γ
    (realField hρ η ε V N ζ (γ ζ)) ζ (states N).subtypeL (states N).subtypeL
    (states N).subtypeL.hasFDerivAt hh.2.2
  have heq := realField_eq hρ η ε V N ζ (γ ζ) hh.2.1.1.le
    (hDV _ (hclock ζ hh.1)).continuousOn (hballs _ hh.2.1.2) hη hηR
  exact hd.congr_deriv heq


theorem coupled_curve_contDiffOn {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ)
    {I J : Set ℝ} (hJ : IsOpen J) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    {V : ℝ → Plane → Plane} (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    (hDV : ∀ t∈I,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈I,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈I,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t∈I,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hclock : ∀ ζ∈J,η^2*ζ∈I)
    {γ : ℝ → states N} (hγD : ∀ t∈J,γ t∈neighborhood N b r)
    (hγ : ∀ t∈J,HasDerivAt γ (realField hρ η ε V N t (γ t)) t) : ContDiffOn ℝ 1 γ J := by
  let K : ℝ≥0 := ⟨WienerExteriorGalerkinLipschitz.jointConstant ρ ε A η N,
    WienerExteriorGalerkinLipschitz.jointConstant_nonneg ρ ε hA0 hη.le N⟩
  apply @contDiffOn_of_actual_ode (states N) (states N).normedAddCommGroup (states N).normedSpace
    (realField hρ η ε V N) J (neighborhood N b r) hJ K
  · exact fun t ht => lipschitzOn_realField hρ ε N hS hconv hA0 (hDV _ (hclock t ht))
      (hdiv _ (hclock t ht)) (hcurl _ (hclock t ht)) hR hballs (hA _ (hclock t ht)) hη hηR
  · exact fun a ha => continuousOn_realField_at_state hV hρ ε N a ha.1.le
      (hballs _ ha.2) hη hηR hclock
  · exact hγD
  · exact hγ

end EulerLean.Patch.WienerGalerkinCurveRegularity
