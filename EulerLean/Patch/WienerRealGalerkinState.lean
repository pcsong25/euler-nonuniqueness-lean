/-
The genuine REAL finite Galerkin state for source PDF85-86.
The ambient symmetric complex high-band range is viewed over the reals;
its coefficient-conjugation fixed locus is a proved closed REAL submodule.
It is genuinely finite dimensional and complete. Small graphs form an
OPEN subset of this real state, not of an incorrectly complexified domain.
The actual coupled field belongs to that real submodule on the physical
small-graph region by its previously proved coefficient reality.
No local ODE, ambient-complex Lipschitz estimate or trajectory is assumed.
-/
import EulerLean.Patch.RadialExteriorTimeContinuity

noncomputable section
namespace EulerLean.Patch.WienerRealGalerkinState
open Set Metric Euler WeightedWienerSpace WienerFiniteHighBand WienerCoupledGalerkin
local notation "E" => Space ℤ

def shapeMap (N : ℕ) : State N →L[ℝ] E :=
  (((projection N).toLinearMap.range.subtypeL : (projection N).toLinearMap.range →L[ℂ] E).restrictScalars ℝ).comp
    (ContinuousLinearMap.snd ℝ Plane (projection N).toLinearMap.range)

theorem shapeMap_apply (N : ℕ) (a : State N) : shapeMap N a=(a.2:E) := rfl

def states (N : ℕ) : Submodule ℝ (State N) :=
  (WienerReality.operator.toContinuousLinearMap.comp (shapeMap N)).toLinearMap.eqLocus (shapeMap N).toLinearMap

theorem mem_states_iff (N : ℕ) (a : State N) :
    a∈states N ↔ WienerReality.reality (a.2:E)=(a.2:E) := Iff.rfl

theorem isClosed_states (N : ℕ) : IsClosed (states N:Set (State N)) :=
  ContinuousLinearMap.isClosed_eqLocus _ _

instance finiteDimensional_states (N : ℕ) : FiniteDimensional ℝ (states N) := by
  have := finiteDimensional_state N
  infer_instance

instance completeSpace_states (N : ℕ) : CompleteSpace (states N) := by
  have := finiteDimensional_state N
  exact (isClosed_states N).isComplete.completeSpace_coe

def small (N : ℕ) : Set (states N) := {a | ‖((a:State N).2:E)‖<1/64}

theorem isOpen_small (N : ℕ) : IsOpen (small N) :=
  isOpen_lt (((shapeMap N).continuous.comp continuous_subtype_val).norm) continuous_const

theorem field_mem_states {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : states N) (ha : ‖((a:State N).2:E)‖≤1/64)
    {S : Set Plane} (hV : ContinuousOn (V (η^2*ζ)) S)
    {R : ℝ} (hball : closedBall (a:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    field hρ η ε V N ζ a∈states N := by
  exact field_reality hρ η ε V N ζ a ha ((mem_states_iff N a).mp a.property) hV hball hη hηR

theorem reflection_mem_range (N : ℕ) (g : (projection N).toLinearMap.range) :
    WienerReality.reality (g:E)∈(projection N).toLinearMap.range := by
  obtain ⟨x,hx⟩ := g.property
  refine ⟨WienerReality.reality x,?_⟩
  exact (projection_reflection N x).symm.trans (congrArg WienerReality.reality hx)

def projectLinear (N : ℕ) : State N →ₗ[ℝ] states N where
  toFun a := ⟨(a.1,⟨(1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E)),
    (projection N).toLinearMap.range.smul_mem _
      ((projection N).toLinearMap.range.add_mem a.2.property (reflection_mem_range N a.2))⟩),by
      change WienerReality.reality ((1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E)))=
        (1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E))
      rw [show WienerReality.reality ((1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E)))=
        (1/2:ℝ) • WienerReality.reality ((a.2:E)+WienerReality.reality (a.2:E)) from
          WienerReality.realLinear.map_smul _ _,WienerReality.reality_add,WienerReality.reality_involutive,add_comm]⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1/2:ℝ) • (((a.2:E)+(b.2:E))+WienerReality.reality ((a.2:E)+(b.2:E)))=
        (1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E))+
          (1/2:ℝ) • ((b.2:E)+WienerReality.reality (b.2:E))
      rw [WienerReality.reality_add]
      module
  map_smul' c a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1/2:ℝ) • (c • (a.2:E)+WienerReality.reality (c • (a.2:E)))=
        c • ((1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E)))
      rw [show WienerReality.reality (c • (a.2:E))=c • WienerReality.reality (a.2:E) from
        WienerReality.realLinear.map_smul _ _]
      module

theorem norm_projectLinear_le (N : ℕ) (a : State N) : ‖projectLinear N a‖≤‖a‖ := by
  change max ‖a.1‖ ‖(1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E))‖≤_
  apply max_le (norm_fst_le a)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hh := mul_le_mul_of_nonneg_left (norm_add_le (a.2:E) (WienerReality.reality (a.2:E)))
    (by norm_num : (0:ℝ)≤1/2)
  rw [WienerReality.norm_reality] at hh
  have hn : ‖(a.2:E)‖≤‖a‖ := norm_snd_le a
  exact (hh.trans_eq (show (1/2:ℝ)*(‖(a.2:E)‖+‖(a.2:E)‖)=‖(a.2:E)‖ by ring)).trans hn

def project (N : ℕ) : State N →L[ℝ] states N :=
  (projectLinear N).mkContinuous 1 (fun a => (norm_projectLinear_le N a).trans_eq (one_mul _).symm)

theorem project_eq_of_mem (N : ℕ) (a : State N) (ha : a∈states N) :
    (project N a:State N)=a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1/2:ℝ) • ((a.2:E)+WienerReality.reality (a.2:E))=(a.2:E)
    rw [(mem_states_iff N a).mp ha]
    module

def realField {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : states N) : states N := project N (field hρ η ε V N ζ a)

theorem realField_eq {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : states N) (ha : ‖((a:State N).2:E)‖≤1/64)
    {S : Set Plane} (hV : ContinuousOn (V (η^2*ζ)) S)
    {R : ℝ} (hball : closedBall (a:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    (realField hρ η ε V N ζ a:State N)=field hρ η ε V N ζ a :=
  project_eq_of_mem N _ (field_mem_states hρ η ε V N ζ a ha hV hball hη hηR)

theorem norm_realField_sub_le {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (a d : states N)
    (ha : ‖((a:State N).2:E)‖≤1/64) (hd : ‖((d:State N).2:E)‖≤1/64)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane} {ζ : ℝ}
    {R A η : ℝ} (hV : DifferentiableOn ℝ (V (η^2*ζ)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hR : 0<R) (hballa : closedBall (a:State N).1 R⊆S) (hballd : closedBall (d:State N).1 R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ (V (η^2*ζ)) x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖realField hρ η ε V N ζ a-realField hρ η ε V N ζ d‖≤
      WienerExteriorGalerkinLipschitz.jointConstant ρ ε A η N*‖a-d‖ := by
  change ‖(realField hρ η ε V N ζ a:State N)-(realField hρ η ε V N ζ d:State N)‖≤_
  rw [realField_eq hρ η ε V N ζ a ha hV.continuousOn hballa hη hηR,
    realField_eq hρ η ε V N ζ d hd hV.continuousOn hballd hη hηR]
  exact WienerExteriorGalerkinLipschitz.field_difference hρ ε N a d ha hd
    ((mem_states_iff N a).mp a.property) ((mem_states_iff N d).mp d.property)
    hS hconv hV hdiv hcurl hR hballa hballd hA hη hηR

theorem continuousOn_realField_at_state {I J : Set ℝ} {V : ℝ → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (a : states N)
    (ha : ‖((a:State N).2:E)‖≤1/64)
    {R η : ℝ} (hball : closedBall (a:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4)
    (hclock : ∀ ζ∈J,η^2*ζ∈I) :
    ContinuousOn (fun ζ:ℝ => realField hρ η ε V N ζ a) J :=
  (project N).continuous.comp_continuousOn
    (RadialExteriorTimeContinuity.continuousOn_field_at_state hV hρ ε N a ha hball hη hηR hclock)

def neighborhood (N : ℕ) (b : Plane) (r : ℝ) : Set (states N) :=
  small N∩(fun a:states N => (a:State N).1) ⁻¹' ball b r

theorem isOpen_neighborhood (N : ℕ) (b : Plane) (r : ℝ) : IsOpen (neighborhood N b r) :=
  (isOpen_small N).inter (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val))

theorem lipschitzOn_realField {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane} {ζ : ℝ}
    {b : Plane} {r R A η : ℝ} (hA0 : 0≤A) (hV : DifferentiableOn ℝ (V (η^2*ζ)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hR : 0<R) (hballs : ∀ c∈ball b r,closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ (V (η^2*ζ)) x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    LipschitzOnWith ⟨WienerExteriorGalerkinLipschitz.jointConstant ρ ε A η N,
      WienerExteriorGalerkinLipschitz.jointConstant_nonneg ρ ε hA0 hη.le N⟩
      (realField hρ η ε V N ζ) (neighborhood N b r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha d hd
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_realField_sub_le hρ ε N a d ha.1.le hd.1.le hS hconv hV hdiv hcurl hR
    (hballs _ ha.2) (hballs _ hd.2) hA hη hηR

end EulerLean.Patch.WienerRealGalerkinState
