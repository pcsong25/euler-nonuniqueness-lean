import EulerLean.Euler.PrescribedPatchEnergyGradient
import EulerLean.Euler.RelativeWorkBound
import EulerLean.Euler.RieszLpBounds

/-!
# Actual relative energy rate with the original exterior bound

Source PDF87. The genuine sharp finite-q self-gradient work and the
bounded exterior work are treated separately. The latter uses only the
actual AE operator bound and the true relative L2 velocity: its L1
majorant is A times the squared velocity norm. All work integrabilities
are proved BEFORE splitting the sum or its spatial integral.

The final selected-time theorem takes actual bounded L1 vorticities with
equal circulation and genuine compact carriers, plus a real smooth compact
spacetime exterior stream and its actual spatial derivative bound. Current
canonical gradient Lq and relative velocity L2/top are DERIVED. The
original physical circulation rate is bounded by twice the sum of the
sharp canonical work and A times the actual relative energy. The actual
exterior derivative is not replaced by a cutoff-vorticity norm. No desired
work/rate/PDE/energy law or intermediate membership is assumed. Temporal
uniform constants and the actual-flow Osgood application remain separate.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchRateBound
open Set Filter MeasureTheory RieszGradientL2
open scoped Topology ENNReal

theorem bounded_work {D:Plane→Plane→L[ℝ]Plane} {w:Plane→Plane} {A:ℝ}
    (hD:AEStronglyMeasurable D volume) (hw:MemLp w 2 volume)
    (hDA:∀ᵐx∂(volume:Measure Plane),‖D x‖≤A):
    Integrable (fun x=>inner ℝ (w x) (D x (w x))) volume ∧
      |∫x,inner ℝ (w x) (D x (w x))|≤A*(eLpNorm w 2 volume).toReal^2:=by
  have hs:=memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable |>.mp hw
  have hApp:Continuous (fun p:((Plane→L[ℝ]Plane)×Plane)=>p.1 p.2):=
    continuous_fst.clm_apply continuous_snd
  have hM: AEStronglyMeasurable (fun x=>inner ℝ (w x) (D x (w x))) volume:=
    hw.aestronglyMeasurable.inner (hApp.comp_aestronglyMeasurable (hD.prodMk hw.aestronglyMeasurable))
  have hp:∀ᵐx∂(volume:Measure Plane),‖inner ℝ (w x) (D x (w x))‖≤A*‖w x‖^2:=by
    filter_upwards [hDA] with x hx
    calc
      _ ≤ ‖w x‖*‖D x (w x)‖:=norm_inner_le_norm _ _
      _ ≤ ‖w x‖*(‖D x‖*‖w x‖):=mul_le_mul_of_nonneg_left ((D x).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖w x‖*(A*‖w x‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (norm_nonneg _)
      _ = _:=by ring
  refine ⟨(hs.const_mul A).mono' hM hp,?_⟩
  have hh:=norm_integral_le_of_norm_le (hs.const_mul A) hp
  rw [integral_const_mul,CalderonZygmundWeakOne.integral_norm_sq_eq_norm_two_sq hw] at hh
  exact hh

theorem split_work_bound {q:ℝ} (hq:1<q) {J D:Plane→Plane→L[ℝ]Plane} {w:Plane→Plane} {A:ℝ}
    (hJ:MemLp J (ENNReal.ofReal q) volume) (hD:AEStronglyMeasurable D volume)
    (hw:MemLp w 2 volume) (hT:MemLp w ⊤ volume)
    (hDA:∀ᵐx∂(volume:Measure Plane),‖D x‖≤A):
    Integrable (fun x=>inner ℝ (w x) ((J x+D x) (w x))) volume ∧
      |∫x,inner ℝ (w x) ((J x+D x) (w x))|≤
        (eLpNorm J (ENNReal.ofReal q) volume).toReal*
        (eLpNorm w 2 volume).toReal^(2-2/q)*(eLpNorm w ⊤ volume).toReal^(2/q)+
        A*(eLpNorm w 2 volume).toReal^2:=by
  have hJw:=RelativeWorkBound.work_bound hq hJ hw hT
  have he:(fun x=>inner ℝ (J x (w x)) (w x))=(fun x=>inner ℝ (w x) (J x (w x))):=
    funext (fun x=>real_inner_comm _ _)
  rw [he] at hJw
  have hDw:=bounded_work hD hw hDA
  have hi:(fun x=>inner ℝ (w x) ((J x+D x) (w x)))=
      (fun x=>inner ℝ (w x) (J x (w x))+inner ℝ (w x) (D x (w x))):=by
    funext x
    rw [add_apply,inner_add_right]
  rw [hi]
  refine ⟨hJw.1.add hDw.1,?_⟩
  rw [integral_add hJw.1 hDw.1]
  exact (abs_add_le _ _).trans (add_le_add hJw.2 hDw.2)

theorem rate_bound_at {q:ℝ} (hq:3≤q) {ω₁ ω₂:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ} {t A:ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    (h₁1:MemLp (ω₁ t) 1 volume) (h₁T:MemLp (ω₁ t) ⊤ volume)
    (h₂1:MemLp (ω₂ t) 1 volume) (h₂T:MemLp (ω₂ t) ⊤ volume)
    (hmass:(∫x,ω₁ t x)=∫x,ω₂ t x) {R:ℝ}
    (hs₁:∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R→ω₁ t x=0)
    (hs₂:∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R→ω₂ t x=0)
    (hDA:∀x,‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x‖≤A):
    let J:Plane→Plane→L[ℝ]Plane:=applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T)
    let w:=fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
    |PrescribedPatchEnergyGradient.rate ω₁ ω₂ P t|≤2*(
      (eLpNorm J (ENNReal.ofReal q) volume).toReal*
      (eLpNorm w 2 volume).toReal^(2-2/q)*(eLpNorm w ⊤ volume).toReal^(2/q)+
      A*(eLpNorm w 2 volume).toReal^2):=by
  have hq1:1<q:=lt_of_lt_of_le (by norm_num: (1:ℝ)<3) hq
  have hωq:MemLp (ω₁ t) (ENNReal.ofReal q) volume:=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T hq1.le
  have hJ:MemLp (applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T):Plane→Plane→L[ℝ]Plane)
      (ENNReal.ofReal q) volume:=(RieszLpBounds.operator_linear_bound hq (CanonicalRelativeWork.memLp_two h₁1 h₁T) hωq).1
  have hw:=PrescribedPatchWorkIdentity.relative_two h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂
  have hT:MemLp (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume:=
    (memLp_top_canonicalVelocity_of_memLp_one_top h₁1 h₁T).sub
      (memLp_top_canonicalVelocity_of_memLp_one_top h₂1 h₂T)
  have hd:Continuous (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y))):=
    ((contDiff_infty_iff_fderiv.mp ((StreamTestDerivatives.contDiff_streamTest hP).comp
      (contDiff_const.prodMk contDiff_id))).2).continuous
  have hh:=split_work_bound hq1 hJ hd.aestronglyMeasurable hw hT (Eventually.of_forall hDA)
  rw [(PrescribedPatchEnergyGradient.rate_eq_gradient_at hP hcP h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂).2,
    abs_mul,abs_of_nonpos (by norm_num: (-2:ℝ)≤0),neg_neg]
  exact mul_le_mul_of_nonneg_left hh.2 (by norm_num)

end EulerLean.Euler.PrescribedPatchRateBound
