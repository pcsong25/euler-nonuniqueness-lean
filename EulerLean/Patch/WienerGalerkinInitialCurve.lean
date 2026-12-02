import EulerLean.Patch.WienerGalerkinCutoffCurve

/-!
# Genuine cutoff Galerkin curves from nonzero real initial states

Source PDF86--87, a prerequisite for analytic restart. The certified
bounded Lipschitz cutoff field is centered at the same disk state, while
primary Picard starts the actual curve at ANY real finite initial state
in its inner ball. The curve solves the actual original Galerkin ODE at
the initial time and wherever it remains in that inner ball. The cutoff
ODE itself holds on the whole supplied horizon.

The companion constructs an actual real finite projection of an arbitrary
real coefficient state and derives the initial inner-ball condition from
contractivity. It assumes no future confinement, uniform cutoff lifetime,
energy inequality or continuation of the infinite contour equation.
The certified public cutoff proof is reused without modifying it or the
private library; subsequent growth and confinement must remove the guard.
-/

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialCurve
open Set Filter Metric Euler WeightedWienerSpace WienerRealGalerkinState WienerCoupledGalerkin
open WienerGalerkinDiskState WienerFiniteHighBand
open scoped Topology NNReal
local notation "E" => Space ℤ

def initialState (N : ℕ) (b : Plane) (g : E) (hReal : WienerReality.reality g=g) : states N :=
  ⟨(b,⟨projection N g,⟨g,rfl⟩⟩),by
    change WienerReality.reality (projection N g)=projection N g
    rw [projection_reflection,hReal]⟩

theorem dist_initialState (N : ℕ) (b : Plane) (g : E) (hReal : WienerReality.reality g=g) :
    dist (initialState N b g hReal) (diskState N b)=‖projection N g‖ := by
  rw [dist_diskState]
  change max ‖b-b‖ ‖projection N g‖=‖projection N g‖
  simp only [sub_self,norm_zero,max_eq_right (norm_nonneg _)]

theorem exists_cutoff_curve (ε : ℝ) (N : ℕ) {T : ℝ} (hT : 0≤T)
    {I : Set ℝ} {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    {V : ℝ → Plane → Plane} (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    (hDV : ∀ t∈I,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈I,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈I,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η δ : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t∈I,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hclock : ∀ ζ∈Icc (-1:ℝ) (T+1),η^2*ζ∈I)
    (hδ : 0<δ) (hδsmall : 2*δ<1/64) (hδr : 2*δ<r)
    (aInit : states N) (hInit : dist aInit (diskState N b) ≤ δ) :
    ∃ γ : ℝ → states N, γ 0=aInit ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N 0 aInit) 0 ∧
      ∀ t∈Ioo (-1:ℝ) (T+1),
        HasDerivAt γ (FiniteODECutoff.extension (diskState N b) δ
          (realField (by norm_num : (0:ℝ)≤0) η ε V N) t (γ t)) t ∧
        (dist (γ t) (diskState N b)≤δ →
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t) := by
  let F := realField (by norm_num : (0:ℝ)≤0) η ε V N
  let a₀ := diskState N b
  let D := closedBall a₀ (2*δ)
  have hD : D⊆neighborhood N b r := closedBall_subset_neighborhood N b hδsmall hδr
  have ha₀ : a₀∈neighborhood N b r := hD (mem_closedBall_self (by positivity : (0:ℝ)≤2*δ))
  let K : ℝ≥0 := ⟨WienerExteriorGalerkinLipschitz.jointConstant 0 ε A η N,
    WienerExteriorGalerkinLipschitz.jointConstant_nonneg 0 ε hA0 hη.le N⟩
  have hLip (t : ℝ) (ht : t∈Icc (-1:ℝ) (T+1)) : LipschitzOnWith K (F t) (neighborhood N b r) :=
    lipschitzOn_realField (by norm_num : (0:ℝ)≤0) ε N hS hconv hA0 (hDV _ (hclock t ht))
      (hdiv _ (hclock t ht)) (hcurl _ (hclock t ht)) hR hballs (hA _ (hclock t ht)) hη hηR
  have hC (a : states N) (ha : a∈neighborhood N b r) :
      ContinuousOn (fun t => F t a) (Icc (-1:ℝ) (T+1)) :=
    continuousOn_realField_at_state hV (by norm_num : (0:ℝ)≤0) ε N a ha.1.le
      (hballs _ ha.2) hη hηR hclock
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC a₀ ha₀)
  have hzeroTime : (0:ℝ)∈Icc (-1:ℝ) (T+1) := by constructor <;> linarith only [hT]
  have hB₀0 : 0≤B₀ := (norm_nonneg _).trans (hB₀ 0 hzeroTime)
  let B : ℝ≥0 := ⟨(K:ℝ)*(2*δ)+B₀,by positivity⟩
  have hB (t : ℝ) (ht : t∈Icc (-1:ℝ) (T+1)) (a : states N) (ha : a∈D) : ‖F t a‖≤B := by
    have hh := (hLip t ht).dist_le_mul a (hD ha) a₀ ha₀
    rw [dist_eq_norm] at hh
    have hnear := mul_le_mul_of_nonneg_left (mem_closedBall.mp ha) K.coe_nonneg
    have hn := norm_add_le (F t a-F t a₀) (F t a₀)
    rw [sub_add_cancel] at hn
    change ‖F t a‖≤(K:ℝ)*(2*δ)+B₀
    exact hn.trans (add_le_add (hh.trans hnear) (hB₀ t ht))
  let H := FiniteODECutoff.extension a₀ δ F
  have hHL (t : ℝ) (ht : t∈Icc (-1:ℝ) (T+1)) : LipschitzWith (K+B*(δ⁻¹).toNNReal) (H t) :=
    FiniteODECutoff.lipschitz_extension hδ ((hLip t ht).mono hD) (hB t ht)
  have hHC (a : states N) : ContinuousOn (fun t => H t a) (Icc (-1:ℝ) (T+1)) :=
    @FiniteODECutoff.continuousOn_extension_time (states N) (states N).normedAddCommGroup (states N).normedSpace a₀ δ hδ F (Icc (-1:ℝ) (T+1)) (fun x hx => hC x (hD hx)) a
  have hHB (t : ℝ) (ht : t∈Icc (-1:ℝ) (T+1)) (a : states N) : ‖H t a‖≤B :=
    @FiniteODECutoff.bound_extension (states N) (states N).normedAddCommGroup (states N).normedSpace a₀ δ hδ F t B (hB t ht) a
  obtain ⟨γ,hγ₀,hγC,hγ⟩ := @FiniteODECutoff.exists_bounded_curve (states N)
    (states N).normedAddCommGroup (states N).normedSpace (completeSpace_states N) H T hT
    (K+B*(δ⁻¹).toNNReal) B hHL hHC hHB aInit
  have hOriginal (t : ℝ) (ht : t∈Ioo (-1:ℝ) (T+1))
      (hdist : dist (γ t) (diskState N b)≤δ) :
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t := by
    have heq : H t (γ t)=F t (γ t) := by
      change FiniteODECutoff.cutoff a₀ δ (γ t) • F t (γ t)=F t (γ t)
      have hcut : FiniteODECutoff.cutoff a₀ δ (γ t)=1 :=
        FiniteODECutoff.cutoff_one hδ hdist
      rw [hcut,one_smul]
    have hd := hγ t ht
    rw [heq] at hd
    exact hd
  have hInitialJet : HasDerivAt γ
      (realField (by norm_num : (0:ℝ)≤0) η ε V N 0 aInit) 0 := by
    have htime : (0:ℝ)∈Ioo (-1:ℝ) (T+1) := by constructor <;> linarith only [hT]
    have hdist : dist (γ 0) (diskState N b)≤δ := by rw [hγ₀]; exact hInit
    simpa only [hγ₀] using hOriginal 0 htime hdist
  exact ⟨γ,hγ₀,hγC,hInitialJet,fun t ht=>⟨hγ t ht,hOriginal t ht⟩⟩

theorem exists_projected_cutoff_curve (ε : ℝ) (N : ℕ) {T : ℝ} (hT : 0≤T)
    {I : Set ℝ} {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    {V : ℝ → Plane → Plane} (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    (hDV : ∀ t∈I,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈I,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈I,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η δ : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ t∈I,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hclock : ∀ ζ∈Icc (-1:ℝ) (T+1),η^2*ζ∈I)
    (hδ : 0<δ) (hδsmall : 2*δ<1/64) (hδr : 2*δ<r)
    (g : E) (hReal : WienerReality.reality g=g) (hg : ‖g‖≤δ) :
    ∃ γ : ℝ → states N, γ 0=initialState N b g hReal ∧
      ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
      HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N 0 (initialState N b g hReal)) 0 ∧
      ∀ t∈Ioo (-1:ℝ) (T+1),
        HasDerivAt γ (FiniteODECutoff.extension (diskState N b) δ
          (realField (by norm_num : (0:ℝ)≤0) η ε V N) t (γ t)) t ∧
        (dist (γ t) (diskState N b)≤δ →
          HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t) := by
  apply exists_cutoff_curve ε N hT hS hconv hV hDV hdiv hcurl hR hA0 hballs hA
    hη hηR hclock hδ hδsmall hδr (initialState N b g hReal)
  rw [dist_initialState]
  exact (norm_projection_le N g).trans hg

end EulerLean.Patch.WienerGalerkinInitialCurve
