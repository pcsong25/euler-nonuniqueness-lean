/-
Actual centroid compactness for nonzero-initial finite Galerkin graphs.
The original coupled ODE gives the genuine centroid jet and its uniform
speed; primary MVT and actual compact range precede Arzela--Ascoli.
Only the initial CENTER equals b. No disk shape, prescribed centroid,
time Lipschitz constant or center-limit oracle is assumed. A supplied
shape subsequence is refined, preserving the same shape limit later.
This reuses the certified public disk proof with its sole disk use
replaced by the actual initial-center equality; no private port is used.
-/
import EulerLean.Patch.WienerGalerkinCentroidCompactness

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialCentroidCompactness
open Set Filter Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerGalerkinCentroidRate WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E" => Space ℤ

theorem exists_centroid_subsequence {T P : ℝ} (hT : 0≤T)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η ε : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hcenter₀ : ∀ N,(γ N 0:State N).1=b)
    (hγ : ∀ N t,t∈Icc (0:ℝ) T →
      HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
      ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖<r)
    (φ : ℕ → ℕ) :
    ∃ c : Time T →ᵇ Plane,∃ ψ : ℕ → ℕ,StrictMono ψ ∧
      TendstoUniformly (fun n (t:Time T) => (γ (φ (ψ n)) t:State (φ (ψ n))).1) c atTop := by
  obtain ⟨U₀,hU₀⟩ := (isCompact_Icc.prod (isCompact_closedBall b r)).exists_bound_of_continuousOn
    (hV.mono (fun p hp => ⟨hp.1,hballs _ hp.2 (mem_closedBall_self hR.le)⟩))
  let U := max U₀ 0
  have hU : 0≤U := le_max_right _ _
  let L : ℝ≥0 := ⟨η^2*(U+2*A*η),by positivity⟩
  let c' (N : ℕ) (t : ℝ) := η • RadialExteriorOperator.mean η (V (η^2*t)) (γ N t:State N).1
    (graph (by norm_num : (0:ℝ)≤0) N ((γ N t:State N).2:E))
  have htime (t : ℝ) (ht : t∈Icc (0:ℝ) T) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hTP⟩
  have hd (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      HasDerivWithinAt (fun t => (γ N t:State N).1) (c' N t) (Icc 0 T) t :=
    (hasDerivAt_center (by norm_num : (0:ℝ)≤0) (hγ N t ht).1).hasDerivWithinAt
  have hbound (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖c' N t‖≤L := by
    have hp := (hγ N t ht).2
    have hc := ball_subset_closedBall (mem_ball_iff_norm.mpr hp.2)
    exact centroid_velocity_bound (by norm_num : (0:ℝ)≤0) N ((γ N t:State N).2:E) hp.1
      ((mem_states_iff N _).mp (γ N t).property) hS hconv (hDV _ (htime t ht))
      (hdiv _ (htime t ht)) (hcurl _ (htime t ht)) hR (hballs _ hc) (hA _ (htime t ht)) hη hηR
      ((hU₀ (η^2*t,(γ N t:State N).1) ⟨htime t ht,hc⟩).trans (le_max_left _ _))
  have hLip (N : ℕ) : LipschitzOnWith L (fun t => (γ N t:State N).1) (Icc (0:ℝ) T) :=
    (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hd N)
      (fun t ht => by exact_mod_cast hbound N t ht)
  let F (n : ℕ) : Time T →ᵇ Plane := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => (γ (φ n) t:State (φ n)).1,(hLip (φ n)).continuousOn.domRestrict⟩
  have hFLip (n : ℕ) : LipschitzWith L (F n) := (hLip (φ n)).to_restrict
  have hFbound (n : ℕ) (t : Time T) : F n t∈closedBall b ((L:ℝ)*T) := by
    have hh := (hLip (φ n)).dist_le_mul t t.property 0 ⟨le_rfl,hT⟩
    rw [hcenter₀,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1] at hh
    exact mem_closedBall.mpr (hh.trans (mul_le_mul_of_nonneg_left t.property.2 L.coe_nonneg))
  let Q : Set (Time T →ᵇ Plane) := range F
  have hLipQ (f : Q) : LipschitzWith L (fun t:Time T => f.val t) := by
    obtain ⟨n,hn⟩ := f.property
    simpa only [← hn] using hFLip n
  have hEq : Equicontinuous ((↑) : Q → Time T → Plane) :=
    (LipschitzWith.uniformEquicontinuous _ L hLipQ).equicontinuous
  have hRange (f : Time T →ᵇ Plane) (t : Time T) (hf : f∈Q) : f t∈closedBall b ((L:ℝ)*T) := by
    obtain ⟨n,rfl⟩ := hf
    exact hFbound n t
  have hCompact : IsCompact (closure Q) := BoundedContinuousFunction.arzela_ascoli
    (closedBall b ((L:ℝ)*T)) (isCompact_closedBall _ _) Q hRange hEq
  obtain ⟨c,_,ψ,hψ,hc⟩ := hCompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨c,ψ,hψ,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hc⟩


end EulerLean.Patch.WienerGalerkinInitialCentroidCompactness
