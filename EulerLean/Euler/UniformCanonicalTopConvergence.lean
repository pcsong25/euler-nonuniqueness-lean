import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.Compactness

/-!
# Actual C_t L-infinity velocity convergence from strong L1/Lq vorticity

Source PDF67, the stated consequence of the canonical estimate (6.5),
with q>2. The actual absolute kernel integrals give the finite pointwise
canonical difference bound. Its RAW essential supremum is bounded by a
finite ofReal quantity BEFORE toReal is used. Actual canonical witnesses
then transfer membership and the estimate to the SAME given velocities.

Strong vorticity quotient paths give genuine continuous global L-infinity
velocity classes, including both endpoints. Simultaneous uniform strong
L1/Lq convergence supplies ONE index before ALL physical times for strong
L-infinity convergence. Every finite and limiting velocity representative
is retained through its actual canonical rows; no pointwise equality of
arbitrary representatives or common spatial null set is asserted.
No uniform vorticity-infinity norm, global velocity-L2 assumption, new
subsequence, desired velocity convergence or flow/PDE oracle is supplied.
This is a consequence of actual strong transport, not a replacement for
proving source inverse-flow compactness or the main nonunique pair.
-/

noncomputable section
namespace EulerLean.Euler.UniformCanonicalTopConvergence
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

theorem memLp_top {q:ℝ} (hq:2<q) {ω:Plane→ℝ} {u:Plane→Plane}
    (h1:MemLp ω 1 volume) (hqq:MemLp ω (ENNReal.ofReal q) volume)
    (hc:∀ᵐ x ∂volume,Integrable (fun y↦ω y • kernel (x-y)) volume ∧ u x=∫y,ω y • kernel (x-y)) :
    MemLp u ⊤ volume :=
  (memLp_top_canonicalVelocity hq h1 hqq).ae_eq (hc.mono fun _ hx↦hx.2.symm)

theorem norm_sub_le {q:ℝ} (hq:2<q) {ω ν:Plane→ℝ} {u v:Plane→Plane}
    (hω1:MemLp ω 1 volume) (hωq:MemLp ω (ENNReal.ofReal q) volume)
    (hν1:MemLp ν 1 volume) (hνq:MemLp ν (ENNReal.ofReal q) volume)
    (hu:∀ᵐ x ∂volume,Integrable (fun y↦ω y • kernel (x-y)) volume ∧ u x=∫y,ω y • kernel (x-y))
    (hv:∀ᵐ x ∂volume,Integrable (fun y↦ν y • kernel (x-y)) volume ∧ v x=∫y,ν y • kernel (x-y)) :
    (eLpNorm (fun x↦u x-v x) ⊤ volume).toReal≤canonicalVelocityBoundConstant q*
      ((eLpNorm (fun x↦ω x-ν x) 1 volume).toReal+(eLpNorm (fun x↦ω x-ν x) (ENNReal.ofReal q) volume).toReal) := by
  let C:=canonicalVelocityBoundConstant q*
    ((eLpNorm (fun x↦ω x-ν x) 1 volume).toReal+(eLpNorm (fun x↦ω x-ν x) (ENNReal.ofReal q) volume).toReal)
  have hC:0≤C:=mul_nonneg (canonicalVelocityBoundConstant_pos q).le
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hb:∀ᵐ x ∂volume,‖u x-v x‖≤C:=by
    filter_upwards [hu,hv] with x hx hy
    rw [hx.2,hy.2]
    exact norm_canonicalVelocity_sub_le hq hω1 hωq hν1 hνq x
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)
  simpa only [eLpNorm_exponent_top,ENNReal.toReal_ofReal hC] using hr

theorem strong_top {q:ℝ} (hq:2<q) {ω:ℝ→Plane→ℝ} {u:ℝ→Plane→Plane}
    (h1:StrongLpPath ω 1 le_rfl volume)
    (hqq:StrongLpPath ω (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (lt_trans one_lt_two hq)) volume)
    (hc:IsCanonicalVelocity ω u) : StrongLpPath u ⊤ le_top volume := by
  have hm (t:ℝ) (ht:t∈Icc (0:ℝ) 1):MemLp (u t) ⊤ volume:=
    memLp_top hq (h1.memLp t ht) (hqq.memLp t ht) (hc t ht)
  refine ⟨hm,?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s:Icc (0:ℝ) 1↦(hm s s.2).toLp (u s)) (𝓝 t) (𝓝 ((hm t t.2).toLp (u t)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb (s:Icc (0:ℝ) 1):‖(hm s s.2).toLp (u s)-(hm t t.2).toLp (u t)‖≤
      canonicalVelocityBoundConstant q*((eLpNorm (fun x↦ω s x-ω t x) 1 volume).toReal+
        (eLpNorm (fun x↦ω s x-ω t x) (ENNReal.ofReal q) volume).toReal):=by
    rw [←MemLp.toLp_sub,Lp.norm_toLp]
    exact norm_sub_le hq (h1.memLp s s.2) (hqq.memLp s s.2) (h1.memLp t t.2) (hqq.memLp t t.2)
      (hc s s.2) (hc t t.2)
  have hs:=((h1.tendsto_eLpNorm_sub_toReal t).add (hqq.tendsto_eLpNorm_sub_toReal t)).const_mul
    (canonicalVelocityBoundConstant q)
  simp only [add_zero,mul_zero] at hs
  exact squeeze_zero (fun _↦norm_nonneg _) hb hs

theorem uniform_top {q:ℝ} (hq:2<q) {ωn:ℕ→ℝ→Plane→ℝ} {ω:ℝ→Plane→ℝ}
    {un:ℕ→ℝ→Plane→Plane} {u:ℝ→Plane→Plane}
    (h1:UniformStrongLpConvergence ωn ω 1 le_rfl volume)
    (hqq:UniformStrongLpConvergence ωn ω (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (lt_trans one_lt_two hq)) volume)
    (hcn:∀n,IsCanonicalVelocity (ωn n) (un n)) (hc:IsCanonicalVelocity ω u) :
    UniformStrongLpConvergence un u ⊤ le_top volume := by
  refine ⟨fun n↦strong_top hq (h1.sequence_path n) (hqq.sequence_path n) (hcn n),
    strong_top hq h1.limit_path hqq.limit_path hc,?_⟩
  intro ε hε
  let C:=canonicalVelocityBoundConstant q
  have hC:0<C:=canonicalVelocityBoundConstant_pos q
  let δ:=ε/(4*C)
  have hδ:0<δ:=div_pos hε (by positivity)
  filter_upwards [h1.uniform δ hδ,hqq.uniform δ hδ] with n hn1 hnq
  intro t ht
  have ha:=hn1 t ht
  have hb:=hnq t ht
  rw [←MemLp.toLp_sub,Lp.norm_toLp] at ha hb ⊢
  apply (norm_sub_le hq ((h1.sequence_path n).memLp t ht) ((hqq.sequence_path n).memLp t ht)
    (h1.limit_path.memLp t ht) (hqq.limit_path.memLp t ht) (hcn n t ht) (hc t ht)).trans_lt
  have hs:=mul_lt_mul_of_pos_left (add_lt_add ha hb) hC
  have he:C*(δ+δ)=ε/2:=by dsimp only [δ]; field_simp; ring
  exact hs.trans (by rw [he]; linarith)

end EulerLean.Euler.UniformCanonicalTopConvergence
