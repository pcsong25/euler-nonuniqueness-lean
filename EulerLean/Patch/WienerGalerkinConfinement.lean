/-
Cutoff-independent confinement of the SAME actual finite REAL Galerkin
curve, source PDF86. A true first contact of its product state distance
is excluded by the derived moving Fourier norm and the actual centroid
jet. Only the first moving norm is small; no second-order norm is assumed
small. All numerical horizon inequalities are independent of the cutoff N.
The final existence application constructs the curve and derives the
exterior amplitude bound from compact data; this lemma performs the
actual confinement step, rather than assuming a future good interval.
-/
import EulerLean.Patch.ClampedExteriorField
import EulerLean.Patch.WienerGalerkinMovingRadiusBootstrap

noncomputable section
namespace EulerLean.Patch.WienerGalerkinConfinement
open Set Filter Metric Euler WeightedWienerSpace WienerFiniteHighBand WienerCoupledGalerkin
open WienerRealGalerkinState WienerGalerkinDiskState WienerFiniteRadiusLift
open WienerGalerkinCentroidRate WienerGalerkinMovingRadiusBootstrap WienerChartRadiusCompatibility
local notation "E" => Space ℤ

theorem actual_curve_confined (ε : ℝ) (N : ℕ) {T : ℝ} (hT : 0≤T)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (univ ×ˢ S))
    (hDV : ∀ t,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η δ U ρ₀ v : ℝ} (hR : 0<R) (hA0 : 0≤A) (hU0 : 0≤U)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hU : ∀ t,∀ c∈ball b r,‖V t c‖≤U)
    (hη : 0<η) (hηR : η≤R/4) (hδ : 0<δ) (hδsmall : 2*δ<1/64) (hδr : 2*δ<r)
    {γ : ℝ → states N} (hγ₀ : γ 0=diskState N b)
    (hγC : ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)))
    (hγ : ∀ t∈Ioo (-1:ℝ) (T+1),dist (γ t) (diskState N b)≤δ →
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    (hv : 0≤v) (hρ : ∀ t∈Icc (0:ℝ) T,0≤ρ₀-v*t ∧ ρ₀-v*t≤1/4)
    (habs : 512*|ε|+2000*A*η^2≤(2/3:ℝ)*v)
    (hshapeT : 2000*A*η^2*T≤δ/4) (hcenterT : η^2*(U+2*A*η)*T≤δ/4) :
    ∀ t∈Icc (0:ℝ) T,
      dist (γ t) (diskState N b)<δ/2 ∧
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t ∧
      ‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖≤2000*A*η^2*t := by
  let a₀ := diskState N b
  let J := Ioo (-1:ℝ) (T+1) ∩ (fun t => dist (γ t) a₀)⁻¹' Iio δ
  have hdistC : ContinuousOn (fun t => dist (γ t) a₀) (Ioo (-1:ℝ) (T+1)) :=
    continuous_dist.comp_continuousOn (hγC.continuousOn.prodMk continuousOn_const)
  have hJ : IsOpen J := hdistC.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have htime (t : ℝ) (ht : t∈Icc (0:ℝ) T) : t∈Ioo (-1:ℝ) (T+1) := by
    constructor <;> linarith only [ht.1,ht.2]
  have hD (t : ℝ) (ht : t∈J) : γ t∈neighborhood N b r := by
    apply closedBall_subset_neighborhood N b hδsmall hδr
    exact mem_closedBall.mpr (ht.2.le.trans (by linarith only [hδ] : δ≤2*δ))
  have hd (t : ℝ) (ht : t∈J) :
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t :=
    hγ t ht.1 ht.2.le
  have hzero : ((γ 0:State N).2:E)=0 := by rw [hγ₀]; rfl
  have hgrowth (τ : ℝ) (hτ : τ∈Icc (0:ℝ) T)
      (hstop : ∀ t∈Icc (0:ℝ) τ,dist (γ t) a₀≤δ/2) :
      ∀ t∈Icc (0:ℝ) τ,‖lift (ρ₀-v*t) N ((γ t:State N).2:E)‖≤2000*A*η^2*t := by
    have hsub : Icc (0:ℝ) τ⊆J := by
      intro t ht
      exact ⟨htime t ⟨ht.1,ht.2.trans hτ.2⟩,(hstop t ht).trans_lt (by linarith only [hδ])⟩
    have hBT : 2000*A*η^2*τ≤1/128 := by
      have hh := mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0≤2000*A*η^2)
      nlinarith only [hh,hshapeT,hδsmall]
    exact fun t ht => (actual_curve_growth ε N hJ hS hconv hV
      (fun t _ => hDV t) (fun t _ => hdiv t) (fun t _ => hcurl t) hR hA0 hballs
      (fun t _ => hA t) hη hηR (fun _ _ => mem_univ _) hD hd hzero hτ.1 hsub hv
      (fun t ht => hρ t ⟨ht.1,ht.2.trans hτ.2⟩) habs hBT).2 t ht |>.1
  have hcenter (τ : ℝ) (hτ : τ∈Icc (0:ℝ) T)
      (hstop : ∀ t∈Icc (0:ℝ) τ,dist (γ t) a₀≤δ/2) :
      ‖(γ τ:State N).1-b‖≤η^2*(U+2*A*η)*τ := by
    have hsub (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : t∈J :=
      ⟨htime t ⟨ht.1,ht.2.trans hτ.2⟩,(hstop t ht).trans_lt (by linarith only [hδ])⟩
    let c' (t : ℝ) := η • RadialExteriorOperator.mean η (V (η^2*t)) (γ t:State N).1
      (graph (by norm_num : (0:ℝ)≤0) N ((γ t:State N).2:E))
    have hc (t : ℝ) (ht : t∈Icc (0:ℝ) τ) :
        HasDerivWithinAt (fun t => (γ t:State N).1) (c' t) (Icc 0 τ) t :=
      (hasDerivAt_center (by norm_num : (0:ℝ)≤0) (hd t (hsub t ht))).hasDerivWithinAt
    have hb (t : ℝ) (ht : t∈Ico (0:ℝ) τ) : ‖c' t‖≤η^2*(U+2*A*η) := by
      have hp := hD t (hsub t (Ico_subset_Icc_self ht))
      exact centroid_velocity_bound (by norm_num : (0:ℝ)≤0) N ((γ t:State N).2:E) hp.1.le
        ((mem_states_iff N _).mp (γ t).property) hS hconv (hDV _) (hdiv _) (hcurl _) hR
        (hballs _ hp.2) (hA _) hη hηR (hU _ _ hp.2)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hc hb τ ⟨hτ.1,le_rfl⟩
    simpa only [hγ₀,diskState_center,sub_zero] using hh
  have hstrict : ∀ t∈Icc (0:ℝ) T,dist (γ t) a₀<δ/2 := by
    apply ContinuousSupportStop.lt_of_stopped_improvement hT (by positivity)
      (hdistC.mono htime) (by rw [hγ₀]; simpa only [a₀,dist_self] using half_pos hδ)
    intro τ hτ hstop
    have hτcc : τ∈Icc (0:ℝ) T := ⟨hτ.1.le,hτ.2⟩
    have hg := hgrowth τ hτcc hstop τ ⟨hτ.1.le,le_rfl⟩
    have hc := hcenter τ hτcc hstop
    have hbshape : ‖((γ τ:State N).2:E)‖≤δ/4 := by
      have hn := norm_radius_le (hρ τ hτcc).1 (lift (ρ₀-v*τ) N ((γ τ:State N).2:E))
      rw [restriction_lift,projection_eq_of_range] at hn
      exact (hn.trans hg).trans ((mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0≤2000*A*η^2)).trans hshapeT)
    have hbcenter : ‖(γ τ:State N).1-b‖≤δ/4 :=
      hc.trans ((mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0≤η^2*(U+2*A*η))).trans hcenterT)
    rw [dist_diskState]
    simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using max_le hbcenter hbshape
  intro t ht
  have hs := hstrict t ht
  exact ⟨hs,hγ t (htime t ht) (hs.le.trans (by linarith only [hδ])),
    hgrowth T ⟨hT,le_rfl⟩ (fun t ht => (hstrict t ht).le) t ht⟩

end EulerLean.Patch.WienerGalerkinConfinement
