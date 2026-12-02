import EulerLean.Euler.BoundedEulerEvolution
import EulerLean.Euler.BoundedEulerClassUniqueness
import EulerLean.Euler.PositiveTimeDilationEvolution
import EulerLean.Euler.WeakHarmonicL2

/-!
# Canonical representatives for bounded Euler time windows

The constructed bounded solution has continuous velocity and flow maps and
the literal inverse composition of the datum. These facts give pointwise
agreement of overlapping windows. Finite spatial L² fixes the pressure
gauge at every time.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedEulerCanonicalWindow
open Set MeasureTheory
open scoped ENNReal

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

structure Regular (e : LagrangianEulerEvolution p hp f) : Prop where
  forward : Continuous (fun z : Icc (0 : ℝ) 1 × Plane => e.flow z.1 z.2)
  inverse : Continuous (fun z : Icc (0 : ℝ) 1 × Plane => e.inverseFlow z.1 z.2)
  velocity : ContinuousOn (Function.uncurry e.velocity) (Icc (0 : ℝ) 1 ×ˢ univ)
  pullback : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, e.vorticity t x = f (e.inverseFlow t x)
  pressure : BoundedEulerTimeAverages.JointPoissonPressure e.velocity e.pressure

theorem exists_regular (p : ℝ) (hp : 1 < p)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f) :
    ∃ e : LagrangianEulerEvolution p hp f, Regular e ∧ Theorem12EvolutionConclusions e := by
  obtain ⟨R, _, hs, X, hX, hflow⟩ := BoundedEulerFlow.exists_limit_regularFlow h1 hTop hc
  obtain ⟨P, hP⟩ := JointPressure.exists_joint_pressure_constructed h1 hTop hs hX
  let e := BoundedEulerEvolution.evolution p hp h1 hTop hs hX hP
  refine ⟨e, ⟨hflow.forward_continuous, hflow.inverse_continuous, ?_, fun _ _ _ => rfl, hP⟩,
    BoundedEulerEvolution.theorem12Conclusions p hp h1 hTop hs hX hP⟩
  exact (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hs hX).2.1

theorem continuous_slices {e : LagrangianEulerEvolution p hp f} (h : Regular e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (e.flow t) ∧ Continuous (e.inverseFlow t) ∧ Continuous (e.velocity t) := by
  have hc : Continuous (fun x : Plane => ((⟨t, ht⟩ : Icc (0 : ℝ) 1), x)) :=
    continuous_const.prodMk continuous_id
  refine ⟨h.forward.comp hc, h.inverse.comp hc, ?_⟩
  exact h.velocity.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

def homeomorph {e : LagrangianEulerEvolution p hp f} (h : Regular e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Plane ≃ₜ Plane := by
  obtain ⟨hX, hY, _⟩ := continuous_slices h ht
  have hi := e.regularLagrangianFlow.inverse_at t ht
  have hYX : e.inverseFlow t ∘ e.flow t = id :=
    Measure.eq_of_ae_eq hi.left_inverse_ae (hY.comp hX) continuous_id
  have hXY : e.flow t ∘ e.inverseFlow t = id :=
    Measure.eq_of_ae_eq hi.right_inverse_ae (hX.comp hY) continuous_id
  exact ⟨⟨e.flow t, e.inverseFlow t, congrFun hYX, congrFun hXY⟩, hX, hY⟩

/-- Change a provably equal initial representative while leaving all solution fields literal. -/
def withDatum {g : Plane → ℝ} (e : LagrangianEulerEvolution p hp f) (h : f = g) :
    LagrangianEulerEvolution p hp g :=
  { e with
    exactTransport := h ▸ e.exactTransport
    initialVorticity := h ▸ e.initialVorticity }

theorem scaled_datum_compact (hc : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun x => a * f x) :=
  HasCompactSupport.smul_left (f := fun _ : Plane => a) hc

/-- At one physical observation time, the smaller chart and the restricted
larger chart describe identical forward and inverse maps and identical velocity
and vorticity representatives after the prescribed amplitude scaling. -/
theorem overlap {s S : ℝ} (hs : 0 < s) (hle : s ≤ S)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {e : LagrangianEulerEvolution p hp (fun x => s * f x)}
    {E : LagrangianEulerEvolution p hp (fun x => S * f x)}
    (he : Regular e) (hE : Regular E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    e.flow t = E.flow ((s / S) * t) ∧ e.inverseFlow t = E.inverseFlow ((s / S) * t) ∧
    e.velocity t = (s / S) • E.velocity ((s / S) * t) ∧
    e.vorticity t = (s / S) • E.vorticity ((s / S) * t) := by
  have hS := hs.trans_le hle
  have ha : 0 < s / S := div_pos hs hS
  have ha₁ : s / S ≤ 1 := (div_le_one hS).mpr hle
  let e' := PositiveTimeDilationEvolution.evolution ha ha₁ E
  have hdat : (fun x => (s / S) * (S * f x)) = fun x => s * f x := by
    funext x
    rw [← mul_assoc, div_mul_cancel₀ _ hS.ne']
  let e'' := withDatum e' hdat
  have hu := BoundedEulerClassUniqueness.uniqueness e e''
    (h1.const_smul s) (hTop.const_smul s) (scaled_datum_compact hc s)
  have ht' := PositiveTimeDilationEvolution.mem_time ha ha₁ ht
  obtain ⟨cx, cy, cu⟩ := continuous_slices he ht
  obtain ⟨cX, cY, cU⟩ := continuous_slices hE ht'
  have hx : e.flow t = E.flow ((s / S) * t) :=
    Measure.eq_of_ae_eq (hu.2.2.1.mono (fun _ h => h t ht)) cx cX
  have hy : e.inverseFlow t = E.inverseFlow ((s / S) * t) :=
    Measure.eq_of_ae_eq (hu.2.2.2 t ht) cy cY
  have hv : e.velocity t = (s / S) • E.velocity ((s / S) * t) :=
    Measure.eq_of_ae_eq (hu.2.1 t ht) cu (cU.const_smul _)
  refine ⟨hx, hy, hv, ?_⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, he.pullback t ht, hE.pullback _ ht', hy,
    ← mul_assoc, div_mul_cancel₀ _ hS.ne']

end EulerLean.Euler.BoundedEulerCanonicalWindow
