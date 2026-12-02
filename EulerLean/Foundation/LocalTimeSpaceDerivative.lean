import EulerLean.Foundation.TimeSpaceIteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Basic

/-!
# Actual mixed derivatives on an arbitrary open spacetime domain

The first-time rate is the ORIGINAL joint Frechet derivative applied to
(1,0). Joint C1 of the actual field derives its pointwise time jet.
Primary product-neighborhood and real interval bases select a single
common cylinder inside the open domain before ALL spatial orders. The
proved cylinder theorem then commutes that genuine first-time derivative
with each actual spatial derivative of the original unchanged field.

Spatial smoothness and joint continuity of the actual rate's spatial
derivatives remain explicit calculus inputs. No first-time jet, higher
mixed jet, time derivative of the rate, moving-tube geometry or joint
time-infinity is supplied as an additional premise. All assertions are
at interior points of the original open domain; no boundary jet is
inferred. This is a locality consumer for source PDF pp.30--32, (4.5),
not an actual Euler-field producer or quantitative material estimate.
-/

noncomputable section
namespace EulerLean.LocalTimeSpaceDerivative
open Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The genuine partial-time derivative, with no assigned jet. -/
def timePartial (G : ℝ × E → F) (p : ℝ × E) : F := fderiv ℝ G p (1,0)

/-- Local product neighborhoods reduce every actual spatial order to the cylinder theorem. -/
theorem hasDerivAt_iteratedFDeriv {S : Set (ℝ × E)} (hS : IsOpen S)
    {G : ℝ × E → F} (hG : ContDiffOn ℝ 1 G S)
    (hSpace : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (t,x)) ((Prod.mk t) ⁻¹' S))
    (hRate : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => timePartial G (t,x)) ((Prod.mk t) ⁻¹' S))
    (hRC : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => timePartial G (p.1,x)) p.2) S)
    {p : ℝ × E} (hp : p ∈ S) :
    ∀ m : ℕ, HasDerivAt (fun t => iteratedFDeriv ℝ m (fun x => G (t,x)) p.2)
      (iteratedFDeriv ℝ m (fun x => timePartial G (p.1,x)) p.2) p.1 := by
  obtain ⟨I,U,hI,hU,ht,hx,hIU⟩ := isOpen_prod_iff.mp hS p.1 p.2 hp
  obtain ⟨a,b,htab,hIab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht)
  have hSub : Ioo a b ×ˢ U ⊆ S :=
    (prod_mono hIab (Subset.refl U)).trans hIU
  have hTime (t : ℝ) (ht : t ∈ Ioo a b) (x : E) (hx : x ∈ U) :
      HasDerivAt (fun s => G (s,x)) (timePartial G (t,x)) t := by
    have hTx : (t,x) ∈ S := hSub ⟨ht,hx⟩
    have hd := (hG.contDiffAt (hS.mem_nhds hTx)).differentiableAt (by norm_num)
    have hh := hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    simpa only [timePartial,Function.comp_def,id_eq] using hh
  have hFlocal (t : ℝ) (ht : t ∈ Ioo a b) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (t,x)) U :=
    (hSpace t).mono (fun x hx => hSub ⟨ht,hx⟩)
  have hRlocal (t : ℝ) (ht : t ∈ Ioo a b) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => timePartial G (t,x)) U :=
    (hRate t).mono (fun x hx => hSub ⟨ht,hx⟩)
  intro m
  exact TimeSpaceIteratedDerivative.hasDerivAt_iteratedFDeriv hU hTime hFlocal hRlocal
    (fun n => (hRC n).mono hSub) m p.1 htab p.2 hx

end EulerLean.LocalTimeSpaceDerivative
