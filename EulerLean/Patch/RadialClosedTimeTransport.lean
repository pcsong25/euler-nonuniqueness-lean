import EulerLean.Patch.RadialGaugeTransport
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Literal radial indicator transport using only closed-time profile data

Joint continuity of a circle-valued profile is derived from its genuine
real-angle pullback through the primary open quotient map, including the
parameter product. The actual time projection then constructs one global
continuous positive profile from ONLY closed-time data. It agrees with
all original profiles at EVERY physical time, including both endpoints.

The previous gauge/IVT adapter now yields literal indicator transport on
the original interval without an extra global-in-time positivity or
continuity premise. Actual map injectivity/path continuity/initial value
and actual transported contour images remain explicit geometric inputs.
No endpoint profile derivative, flow, measure preservation or PDE is
assumed or constructed in this adapter.
-/

noncomputable section
namespace EulerLean.Patch.RadialClosedTimeTransport
open Set Filter Euler
open scoped Topology

theorem continuous_circle_of_real {A : Type*} [TopologicalSpace A] {R : A → Real.Angle → ℝ}
    (hR : Continuous (fun p : A × ℝ ↦ R p.1 p.2)) : Continuous (Function.uncurry R) := by
  have hq : IsOpenQuotientMap (fun p : A × ℝ ↦ (p.1,(p.2 : Real.Angle))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.isQuotientMap.continuous_iff.mpr hR

def clampProfile {T : ℝ} (hT : 0≤T) (R : ℝ → Real.Angle → ℝ)
    (t : ℝ) (θ : Real.Angle) : ℝ := R (projIcc 0 T hT t) θ

lemma clampProfile_eq {T : ℝ} (hT : 0≤T) (R : ℝ → Real.Angle → ℝ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) T) (θ : Real.Angle) : clampProfile hT R t θ=R t θ := by
  simp only [clampProfile,projIcc_of_mem hT ht]

theorem continuous_clampProfile {T : ℝ} (hT : 0≤T) {R : ℝ → Real.Angle → ℝ}
    (hR : ContinuousOn (fun p : ℝ×ℝ ↦ R p.1 p.2) (Icc 0 T ×ˢ univ)) :
    Continuous (Function.uncurry (clampProfile hT R)) := by
  apply continuous_circle_of_real
  have hc : Continuous (fun p : ℝ×ℝ ↦ ((projIcc 0 T hT p.1 : ℝ),p.2)) :=
    ((continuous_subtype_val.comp (continuous_projIcc (h:=hT))).comp continuous_fst).prodMk continuous_snd
  have hh := hR.comp hc.continuousOn (s:=univ) (fun p _ ↦ ⟨(projIcc 0 T hT p.1).property,mem_univ _⟩)
  exact continuousOn_univ.mp hh

theorem indicator_transport {F : Type*} [Zero F] {T m : ℝ} (hT : 0≤T)
    {R : ℝ → Real.Angle → ℝ} {X : ℝ → Plane → Plane}
    (hR : ContinuousOn (fun p : ℝ×ℝ ↦ R p.1 p.2) (Icc 0 T ×ˢ univ))
    (hm : 0<m) (hLower : ∀t∈Icc (0:ℝ) T,∀θ,m≤R t θ)
    (hX : ∀t∈Icc (0:ℝ) T,Function.Injective (X t))
    (hPath : ∀x,ContinuousOn (fun t ↦ X t x) (Icc 0 T))
    (hZero : ∀x,X 0 x=x)
    (hBoundary : ∀t∈Icc (0:ℝ) T,
      X t '' Set.range (RadialDomain.contour (fun θ ↦ R 0 θ))=
        Set.range (RadialDomain.contour (fun θ ↦ R t θ))) (v : F) :
    ∀t∈Icc (0:ℝ) T,∀x,
      (RadialDomain.domain (fun θ ↦ R t θ)).indicator (fun _ ↦ v) (X t x)=
        (RadialDomain.domain (fun θ ↦ R 0 θ)).indicator (fun _ ↦ v) x := by
  have h0 : (0:ℝ)∈Icc (0:ℝ) T := ⟨le_rfl,hT⟩
  have hBound (t : ℝ) (θ : Real.Angle) : m≤clampProfile hT R t θ :=
    hLower _ (projIcc 0 T hT t).property θ
  have hBdry : ∀t∈Icc (0:ℝ) T,
      X t '' Set.range (RadialDomain.contour (fun θ ↦ clampProfile hT R 0 θ))=
        Set.range (RadialDomain.contour (fun θ ↦ clampProfile hT R t θ)) := by
    intro t ht
    simpa only [clampProfile_eq hT R h0,clampProfile_eq hT R ht] using hBoundary t ht
  intro t ht x
  have hh := RadialGaugeTransport.indicator_transport (continuous_clampProfile hT hR) hm hBound hX hPath hZero hBdry v t ht x
  simpa only [clampProfile_eq hT R h0,clampProfile_eq hT R ht] using hh

end EulerLean.Patch.RadialClosedTimeTransport
