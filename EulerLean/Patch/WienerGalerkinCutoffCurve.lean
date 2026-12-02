/-
Actual bounded-cutoff finite REAL Galerkin curves on a prescribed horizon.
Local spatial bounds and time continuity of the literal physical field
produce a bounded globally Lipschitz extension; primary Picard constructs
ONE actual C1 curve. Its derivative equals the original field wherever
that curve lies in the inner state ball, by a proved cutoff identity.
No future confinement or cutoff-independent original-flow lifetime is
assumed. The next first-contact application proves this inner-ball condition.
-/
import EulerLean.Patch.WienerGalerkinDiskState
import EulerLean.Patch.FiniteODECutoff

noncomputable section
namespace EulerLean.Patch.WienerGalerkinCutoffCurve
open Set Filter Metric Euler WienerCoupledGalerkin WienerRealGalerkinState WienerGalerkinDiskState
open scoped Topology NNReal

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
    (hδ : 0<δ) (hδsmall : 2*δ<1/64) (hδr : 2*δ<r) :
    ∃ γ : ℝ → states N, γ 0=diskState N b ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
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
    (K+B*(δ⁻¹).toNNReal) B hHL hHC hHB a₀
  refine ⟨γ,hγ₀,hγC,?_⟩
  intro t ht
  refine ⟨hγ t ht,?_⟩
  intro hdist
  have heq : H t (γ t)=F t (γ t) := by
    change FiniteODECutoff.cutoff a₀ δ (γ t) • F t (γ t)=F t (γ t)
    have hcut : FiniteODECutoff.cutoff a₀ δ (γ t)=1 := by
      apply FiniteODECutoff.cutoff_one hδ
      exact hdist
    rw [hcut,one_smul]
  have hd := hγ t ht
  rw [heq] at hd
  exact hd

end EulerLean.Patch.WienerGalerkinCutoffCurve
