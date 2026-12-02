/-
Actual local REAL finite Galerkin curves, source PDF85-86.
Primary Picard-Lindelof is applied only after deriving time continuity and
state Lipschitz bounds on the genuine open real state domain. A local
bound at the initial state and the actual Lipschitz constant supply the
Picard speed bound; the interval is then genuinely shortened. Continuity
of the constructed curve keeps it inside the original physical domain.
The projected real RHS equals the literal coupled field there.
No trajectory, prescribed centroid, desired local ODE certificate or
cutoff-uniform lifetime is assumed. Infinite-cutoff evolution and patch
transport identification remain separate obligations.
-/
import EulerLean.Patch.WienerRealGalerkinState
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
namespace EulerLean.Patch.WienerGalerkinLocalExistence
open Set Filter Metric Euler WienerRealGalerkinState WienerCoupledGalerkin
open scoped Topology NNReal

theorem exists_local_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {J : Set ℝ} {D : Set E} (hJ : IsOpen J) (hD : IsOpen D)
    {K : ℝ≥0} (hLip : ∀ t∈J,LipschitzOnWith K (F t) D)
    (hC : ∀ x∈D,ContinuousOn (fun t => F t x) J)
    {t₀ : ℝ} (ht₀ : t₀∈J) {x₀ : E} (hx₀ : x₀∈D) :
    ∃ e : ℝ, 0<e ∧ ∃ γ : ℝ → E, γ t₀=x₀ ∧
      ∀ t∈Ioo (t₀-e) (t₀+e), t∈J ∧ γ t∈D ∧ HasDerivAt γ (F t (γ t)) t := by
  obtain ⟨u,hu,huJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ht₀)
  obtain ⟨v,hv,hvD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx₀)
  let a : ℝ≥0 := ⟨v/2,by positivity⟩
  have ha : 0<(a:ℝ) := by change 0<v/2; positivity
  have hball : closedBall x₀ (a:ℝ)⊆D := by
    intro x hx
    apply hvD
    rw [mem_ball]
    exact (mem_closedBall.mp hx).trans_lt (by change v/2<v; linarith)
  have htime : Icc (t₀-u/2) (t₀+u/2)⊆J := by
    intro t ht
    apply huJ
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hu]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hC x₀ hx₀).mono htime)
  have hcenter : t₀∈Icc (t₀-u/2) (t₀+u/2) := by constructor <;> linarith
  have hB0 : 0≤B := (norm_nonneg _).trans (hB t₀ hcenter)
  let L : ℝ≥0 := ⟨(K:ℝ)*a+B,by positivity⟩
  let e := min (u/2) ((a:ℝ)/((L:ℝ)+1))
  have he : 0<e := lt_min (by positivity) (by positivity)
  have heU : e≤u/2 := min_le_left _ _
  have heL : e*((L:ℝ)+1)≤a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hetime : Icc (t₀-e) (t₀+e)⊆J := by
    apply Subset.trans _ htime
    intro t ht
    constructor <;> linarith only [ht.1,ht.2,heU]
  let tbase : Icc (t₀-e) (t₀+e) := ⟨t₀,by constructor <;> linarith⟩
  have hPL : IsPicardLindelof F tbase x₀ a 0 L K := by
    refine ⟨fun t ht => (hLip t (hetime ht)).mono hball,
      fun x hx => (hC x (hball hx)).mono hetime,?_,?_⟩
    · intro t ht x hx
      have ht' : t∈Icc (t₀-u/2) (t₀+u/2) := by constructor <;> linarith only [ht.1,ht.2,heU]
      have hh := (hLip t (hetime ht)).dist_le_mul x (hball hx) x₀ hx₀
      rw [dist_eq_norm,dist_eq_norm] at hh
      have hn := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg
      rw [dist_eq_norm] at hn
      calc
        ‖F t x‖ = ‖(F t x-F t x₀)+F t x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖F t x-F t x₀‖+‖F t x₀‖ := norm_add_le _ _
        _ ≤ (K:ℝ)*a+B := add_le_add (hh.trans hn) (hB t ht')
    · change (L:ℝ)*max ((t₀+e)-t₀) (t₀-(t₀-e))≤(a:ℝ)-0
      simp only [add_sub_cancel_left,sub_sub_cancel,max_self,sub_zero]
      nlinarith only [heL,he]
  obtain ⟨γ,hγ₀,hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγat : HasDerivAt γ (F t₀ (γ t₀)) t₀ :=
    (hγ t₀ tbase.property).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨d,hd,hdD⟩ := Metric.mem_nhds_iff.mp
    (hγat.continuousAt.preimage_mem_nhds (hD.mem_nhds (hγ₀ ▸ hx₀)))
  refine ⟨min e d,lt_min he hd,γ,hγ₀,?_⟩
  intro t ht
  have hem := min_le_left e d
  have hdm := min_le_right e d
  have htopen : t∈Ioo (t₀-e) (t₀+e) := by constructor <;> linarith only [ht.1,ht.2,hem]
  have htd : t∈ball t₀ d := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith only [ht.1,ht.2,hdm]
  exact ⟨hetime (Ioo_subset_Icc_self htopen),hdD htd,
    (hγ t (Ioo_subset_Icc_self htopen)).hasDerivAt (Icc_mem_nhds htopen.1 htopen.2)⟩

theorem exists_local_coupled_curve {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ)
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
      ∀ ζ∈Ioo (ζ₀-e) (ζ₀+e), ζ∈J ∧ γ ζ∈neighborhood N b r ∧
        HasDerivAt (fun t => (γ t:State N)) (field hρ η ε V N ζ (γ ζ)) ζ := by
  let K : ℝ≥0 := ⟨WienerExteriorGalerkinLipschitz.jointConstant ρ ε A η N,
    WienerExteriorGalerkinLipschitz.jointConstant_nonneg ρ ε hA0 hη.le N⟩
  have hL (ζ : ℝ) (hζ : ζ∈J) : LipschitzOnWith K (realField hρ η ε V N ζ) (neighborhood N b r) :=
    lipschitzOn_realField hρ ε N hS hconv hA0 (hDV _ (hclock ζ hζ))
      (hdiv _ (hclock ζ hζ)) (hcurl _ (hclock ζ hζ)) hR hballs (hA _ (hclock ζ hζ)) hη hηR
  have hC (a : states N) (ha : a∈neighborhood N b r) :
      ContinuousOn (fun ζ => realField hρ η ε V N ζ a) J :=
    continuousOn_realField_at_state hV hρ ε N a ha.1.le (hballs _ ha.2) hη hηR hclock
  obtain ⟨e,he,γ,hγ₀,hγ⟩ := @exists_local_curve (states N) (states N).normedAddCommGroup
    (states N).normedSpace (completeSpace_states N) (realField hρ η ε V N) J (neighborhood N b r)
    hJ (isOpen_neighborhood N b r) K hL hC ζ₀ hζ₀ a₀
      (show a₀∈neighborhood N b r from ⟨ha₀,hb₀⟩)
  refine ⟨e,he,γ,hγ₀,?_⟩
  intro ζ hζ
  have hh := hγ ζ hζ
  refine ⟨hh.1,hh.2.1,?_⟩
  have hd := @HasFDerivAt.comp_hasDerivAt ℝ _ (states N) (states N).normedAddCommGroup
    (states N).normedSpace (State N) inferInstance inferInstance γ
    (realField hρ η ε V N ζ (γ ζ)) ζ (states N).subtypeL (states N).subtypeL
    (states N).subtypeL.hasFDerivAt hh.2.2
  have heq := realField_eq hρ η ε V N ζ (γ ζ) hh.2.1.1.le
    (hDV _ (hclock ζ hh.1)).continuousOn (hballs _ hh.2.1.2) hη hηR
  exact hd.congr_deriv heq

end EulerLean.Patch.WienerGalerkinLocalExistence
