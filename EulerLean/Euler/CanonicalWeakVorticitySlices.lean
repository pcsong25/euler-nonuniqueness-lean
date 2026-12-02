import EulerLean.Euler.CanonicalWeakVorticityCompactness
import EulerLean.Foundation.WeakLpTimeSlices

/-!
# Actual a.e.-time L1 and Lq bounds of the weak Euler vorticity limit

Source PDF65, bounds in the weak compactness passage. The original specified
finite Euler vorticities equal their actual spacetime L2 representatives a.e.
BEFORE Fubini. Genuine MP norm conservation then proves each class's slice
Lp bound from the actual initial seminorm, for every finite p>=1.

The proved temporal-restriction weak-limit argument gives genuine slice Lp
membership and the SAME raw bound for a.e. physical time. The real q>=3
wrapper derives BOTH initial L1 and Lq bounds from the common initial sum,
with true initial finiteness before every real-norm conversion. Each limit
norm is at most M individually; no sharper sum-at-most-M claim is made.

No limiting slice bound, slice convergence, pressure, limiting Euler/flow or
canonical identity is an input. The weak pairing premise is constructed by
CanonicalWeakVorticityCompactness. An every-time representative, strong time
vorticity paths and canonical/weak Euler identification remain separate.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakVorticitySlices
open Set Filter MeasureTheory Measure CompactLabelTransport BoundedEulerTransport BoundedEulerTimeAverages
open scoped ENNReal Topology NNReal

section Construction
variable (w₀ : ℕ → Plane → ℝ) (h1 : ∀ n, MemLp (w₀ n) 1 volume)
  (hTop : ∀ n, MemLp (w₀ n) ⊤ volume) {R : ℝ}
  (hs : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
  (X : ℕ → ℕ → ℝ → C(Labels R,Plane))
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))

theorem class_slice_eq (n : ℕ) :
    ∀ᵐ t ∂timeMeasure,
      (fun x => SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n) (t,x))
        =ᵐ[volume] vorticity (w₀ n) R (X n) t := by
  let F : ℝ×Plane → ℝ := SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)
  have he : F=ᵐ[WeakEquation.spacetimeVolume] Function.uncurry (vorticity (w₀ n) R (X n)) :=
    MemLp.coeFn_toLp _
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at he
  exact ae_ae_of_ae_prod he

theorem limit_slice_memLp_bound {p : ℝ≥0} (hp : 1≤p) {C : ℝ≥0∞} (hC : C<⊤)
    (hinit : ∀ n, eLpNorm (w₀ n) p volume≤C)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n)
        (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ᵐ t ∂timeMeasure, MemLp (fun x => w (t,x)) p volume ∧
      eLpNorm (fun x => w (t,x)) p volume≤C := by
  have hb (n : ℕ) : ∀ᵐ t ∂timeMeasure,
      eLpNorm (fun x => SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n) (t,x)) p volume≤C := by
    filter_upwards [class_slice_eq w₀ h1 hTop hs X hX n,ae_restrict_mem measurableSet_Ioo] with t ht htm
    rw [eLpNorm_congr_ae ht,norms (h1 n) (hTop n) (hs n) (hX n) p t (Ioo_subset_Icc_self htm)]
    exact hinit n
  exact WeakLpTimeSlices.memLp_slices_of_measure_eq Flow.spacetimeVolume_eq_restrictedTime_prod hp hC hb hweak

theorem limit_l1_lq_slices {q : ℝ} (hq : 3≤q) {M : ℝ}
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal+
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n)
        (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ᵐ t ∂timeMeasure,
      (MemLp (fun x => w (t,x)) 1 volume ∧ eLpNorm (fun x => w (t,x)) 1 volume≤ENNReal.ofReal M) ∧
      (MemLp (fun x => w (t,x)) (ENNReal.ofReal q) volume ∧
        eLpNorm (fun x => w (t,x)) (ENNReal.ofReal q) volume≤ENNReal.ofReal M) := by
  have hq0 : 0≤q := by linarith
  have hp : (1:ℝ≥0)≤Real.toNNReal q := by
    exact_mod_cast (show (1:ℝ)≤(Real.toNNReal q:ℝ) by rw [Real.coe_toNNReal q hq0]; linarith)
  have hb1 (n : ℕ) : eLpNorm (w₀ n) 1 volume≤ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal (h1 n).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hM n))
  have hbq (n : ℕ) : eLpNorm (w₀ n) (ENNReal.ofReal q) volume≤ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal (initial_memLp (hTop n) (hs n) (ENNReal.ofReal q)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hM n))
  have ha := limit_slice_memLp_bound w₀ h1 hTop hs X hX (p := 1) le_rfl ENNReal.ofReal_lt_top hb1 hweak
  have hb := limit_slice_memLp_bound w₀ h1 hTop hs X hX hp ENNReal.ofReal_lt_top hbq hweak
  filter_upwards [ha,hb] with t ht hqt
  exact ⟨ht,hqt⟩

end Construction
end EulerLean.Euler.CanonicalWeakVorticitySlices
