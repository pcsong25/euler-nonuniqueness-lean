/-
A literal continuous time extension of an exterior field given only on a
closed physical time interval. Clamping changes no original closed-time
slice and preserves every spatial derivative, divergence, curl and bound.
Only time continuity is asserted: the clamped field is an auxiliary field
for the finite Galerkin construction, not a smooth extension of the source.
-/
import EulerLean.Patch.WienerGalerkinCutoffCurve

noncomputable section
namespace EulerLean.Patch.ClampedExteriorField
open Set Metric Euler

def time (T t : ℝ) : ℝ := max 0 (min T t)
def field (T : ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : Plane → Plane := V (time T t)

theorem continuous_time (T : ℝ) : Continuous (time T) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem time_mem {T : ℝ} (hT : 0≤T) (t : ℝ) : time T t∈Icc 0 T := by
  exact ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩

theorem time_eq {T t : ℝ} (ht : t∈Icc 0 T) : time T t=t := by
  rw [time,min_eq_right ht.2,max_eq_right ht.1]

theorem field_eq {T t : ℝ} (ht : t∈Icc 0 T) (V : ℝ → Plane → Plane) : field T V t=V t := by
  rw [field,time_eq ht]

theorem continuousOn_field {T : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ S)) :
    ContinuousOn (Function.uncurry (field T V)) (univ ×ˢ S) := by
  apply hV.comp (((continuous_time T).comp continuous_fst).prodMk continuous_snd).continuousOn
  intro p hp
  exact ⟨time_mem hT p.1,hp.2⟩

theorem differentiableOn_field {T : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ∀ t∈Icc 0 T,DifferentiableOn ℝ (V t) S) (t : ℝ) :
    DifferentiableOn ℝ (field T V t) S := hV _ (time_mem hT t)

theorem divergence_field {T : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ∀ t∈Icc 0 T,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (t : ℝ) (x : Plane) (hx : x∈S) :
    PlanarDivCurl.divergenceMap (fderiv ℝ (field T V t) x)=0 := hV _ (time_mem hT t) x hx

theorem curl_field {T : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ∀ t∈Icc 0 T,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (t : ℝ) (x : Plane) (hx : x∈S) :
    PlanarConvection.curlMap (fderiv ℝ (field T V t) x)=0 := hV _ (time_mem hT t) x hx

theorem derivative_bound {T A : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ∀ t∈Icc 0 T,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (t : ℝ) (x : Plane) (hx : x∈S) : ‖fderiv ℝ (field T V t) x‖≤A := hV _ (time_mem hT t) x hx

theorem value_bound {T U : ℝ} (hT : 0≤T) {S : Set Plane} {V : ℝ → Plane → Plane}
    (hV : ∀ t∈Icc 0 T,∀ x∈S,‖V t x‖≤U)
    (t : ℝ) (x : Plane) (hx : x∈S) : ‖field T V t x‖≤U := hV _ (time_mem hT t) x hx

end EulerLean.Patch.ClampedExteriorField
