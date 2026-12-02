import EulerLean.Euler.LocalMPComposition

/-!
# Actual static MP composition stability from the proved joint theorem

Source PDF65-66, the static composition step needed for genuine inverse
identities. The already proved LocalMPComposition varying-field theorem
specializes to the SINGLE atom-time measure dirac(0). Primary integrability
of constant-time lifts precedes the product integrals. Actual Fubini then
normalizes their genuine norm integrals to the spatial integrals.

The conclusion is genuine local L1 composition convergence with all
integrabilities proved. The limiting rough field need not be continuous.
The pointwise map limit, actual MP maps, local source error and tube guards
are explicit intermediate analytic data, to be derived from the actual
approximating inverse pairs in the next application. No inverse identity,
flow, desired composition limit or private proof port is assumed.
-/

noncomputable section
namespace EulerLean.Euler.StaticMPComposition
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

/-- A genuine integral on the atom-time product is exactly the spatial
integral; integrability precedes this Fubini normalization. -/
theorem integral_dirac_prod_norm {ν : Measure Plane} [SFinite ν] {f : Plane → Plane} (hf : Integrable f ν) :
    (∫ p : ℝ × Plane, ‖f p.2‖ ∂(Measure.dirac (0 : ℝ)).prod ν) = ∫ x, ‖f x‖ ∂ν := by
  rw [integral_prod _ (hf.norm.comp_snd (Measure.dirac (0 : ℝ)))]
  simp

/-- The proved joint MP composition theorem specializes to actual static
maps. This uses its genuine L1 density and BOTH MP errors, without assuming
continuity of the limiting rough field or a desired composition limit. -/
theorem varying_composition_tendsto {fn : ℕ → Plane → Plane} {f : Plane → Plane}
    {gn : ℕ → Plane → Plane} {g : Plane → Plane}
    (hfn : ∀ n, Measurable (fn n)) (hf : Measurable f)
    (hgn : ∀ n, MeasurePreserving (gn n) volume volume) (hg : MeasurePreserving g volume volume)
    (R S : ℝ) (hfI : Integrable f (volume.restrict (Metric.ball (0 : Plane) S)))
    (hErr : ∀ n, Integrable (fun x => fn n x - f x) (volume.restrict (Metric.ball (0 : Plane) S)))
    (hError : Tendsto (fun n => ∫ x in Metric.ball (0 : Plane) S, ‖fn n x - f x‖) atTop (𝓝 0))
    (hTuben : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) R), gn n x ∈ Metric.ball (0 : Plane) S)
    (hTube : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) R), g x ∈ Metric.ball (0 : Plane) S)
    (hconv : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) R),
      Tendsto (fun n => gn n x) atTop (𝓝 (g x))) :
    (∀ n, Integrable (fun x => fn n (gn n x) - f (g x)) (volume.restrict (Metric.ball (0 : Plane) R))) ∧
      Tendsto (fun n => ∫ x in Metric.ball (0 : Plane) R, ‖fn n (gn n x) - f (g x)‖) atTop (𝓝 0) := by
  let μ : Measure ℝ := Measure.dirac 0
  have hprodError : Tendsto (fun n => ∫ p : ℝ × Plane, ‖fn n p.2 - f p.2‖
      ∂μ.prod (volume.restrict (Metric.ball (0 : Plane) S))) atTop (𝓝 0) :=
    hError.congr' (Eventually.of_forall fun n => (integral_dirac_prod_norm (hErr n)).symm)
  have hlift {P : Plane → Prop} (h : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) R), P x) :
      ∀ᵐ p ∂μ.prod (volume.restrict (Metric.ball (0 : Plane) R)), P p.2 :=
    (quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict (Metric.ball (0 : Plane) R))).ae h
  have h := LocalMPComposition.varying_composition_tendsto (μ := μ)
    (un := fun n _ x => fn n x) (v := fun _ x => f x)
    (Xn := fun n _ x => gn n x) (X := fun _ x => g x)
    (fun n => (hfn n).comp measurable_snd) (hf.comp measurable_snd)
    (fun n => (hgn n).measurable.comp measurable_snd) (hg.measurable.comp measurable_snd)
    (fun n => Eventually.of_forall fun _ => hgn n) (Eventually.of_forall fun _ => hg)
    R S (hfI.comp_snd μ) (fun n => (hErr n).comp_snd μ) hprodError
    (fun n => hlift (hTuben n)) (hlift hTube) (hlift hconv)
  have hI (n : ℕ) : Integrable (fun x => fn n (gn n x) - f (g x))
      (volume.restrict (Metric.ball (0 : Plane) R)) := (h.1 n).of_comp_snd (by simp [μ])
  exact ⟨hI, h.2.congr' (Eventually.of_forall fun n => integral_dirac_prod_norm (hI n))⟩

end EulerLean.Euler.StaticMPComposition
