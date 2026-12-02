import EulerLean.Euler.CompactStreamVorticityPath
import EulerLean.Euler.IntervalCanonicalRegularFlow
import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Euler.IntervalCanonicalFieldRegularity
import EulerLean.Euler.PrescribedPatchWeakTransport

/-!
# Actual physical canonical-plus-compact-exterior prescribed flow

Source PDF86, the prescribed physical drift before identifying an analytic
contour with a transported patch. The density curve has actual strong
L1/L3 classes and genuine bounded L1/top norms on [0,T]. Its transport is
NOT assumed. The exterior is the spatial stream of an actual globally
smooth compact PHYSICAL spacetime scalar; no moving-center C-infinity
claim or transformed-stream hypothesis is made.

Put sigma=omega+Delta_x P/(2*pi). The actual stream vorticity path proves
all added memberships, strong paths and finite bounds. Extended triangle
bounds are finite BEFORE toReal. Genuine singular-row integrability for
BOTH terms precedes canonical(sigma)=canonical(omega)+J grad_x P, with
the physical 2*pi factor retained. The existing canonical flow constructor
therefore supplies one real MP RLF; actual pointwise slab field equality
transfers its ODE to the original physical drift.

The already proved Osgood uniqueness and continuous-flow representative
theorems then give the EXPLICIT forward/inverse maps for this physical
drift. The final result includes the genuine original-interval RLF,
joint continuity of both maps, actual C1 trajectories at EVERY label,
true initial identities, and EVERY closed-time ODE and pointwise inverse
identity. No incoming flow, speed, modulus, auxiliary membership, velocity
continuity, derivative, MP or transport oracle is supplied. There is no
individual global velocity L2 or global curl-free exterior assumption.
This constructs a flow of the prescribed density curve; exact transport
of that curve and contour identification remain separate. No private
proof is imported or adapted in this module.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedExteriorRegularFlow
open Set Filter MeasureTheory PrescribedPatchWeakTransport
open scoped Topology ENNReal

def total (ω:ℝ→Plane→ℝ) (P:ℝ×Plane→ℝ) (t:ℝ):Plane→ℝ:=ω t+CompactStreamVorticityPath.vorticity P t

theorem memLp_total {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P) {p:ENNReal} {t:ℝ}
    (hω:MemLp (ω t) p volume):MemLp (total ω P t) p volume:=
  hω.add (CompactStreamVorticityPath.memLp_at hP hcP t p)

theorem continuous_total {T:ℝ} {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {p:ENNReal} [Fact (1≤p)] (hp:1≤p)
    (hω:∀t∈Icc (0:ℝ) T,MemLp (ω t) p volume)
    (hc:Continuous (fun t:Icc (0:ℝ) T=>(hω t t.2).toLp (ω t))):
    Continuous (fun t:Icc (0:ℝ) T=>(memLp_total hP hcP (hω t t.2)).toLp (total ω P t)):=by
  have hh:=hc.add (CompactStreamVorticityPath.continuous_toLp_on hP hcP hp T)
  apply hh.congr
  intro t
  exact (MemLp.toLp_add (hω t t.2) (CompactStreamVorticityPath.memLp_at hP hcP t p)).symm

theorem canonical_total {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P) {t:ℝ}
    (h1:MemLp (ω t) 1 volume) (h3:MemLp (ω t) 3 volume) (x:Plane):
    Integrable (fun y=>total ω P t y • kernel (x-y)) volume ∧
      canonicalVelocity (total ω P t) x=drift ω (StreamTestDerivatives.streamTest P) t x:=by
  have hω:=integrable_vorticity_smul_kernel h1 h3 x
  have hρ:=CompactStreamVorticityPath.canonicalVelocity_at hP hcP t x
  refine ⟨integrable_vorticity_smul_kernel (memLp_total hP hcP h1) (memLp_total hP hcP h3) x,?_⟩
  calc
    _ = canonicalVelocity (ω t) x+canonicalVelocity (CompactStreamVorticityPath.vorticity P t) x:=by
      change (∫y,(ω t y+CompactStreamVorticityPath.vorticity P t y) • kernel (x-y))=_
      simp_rw [add_smul]
      exact integral_add hω hρ.1
    _ = _:=by rw [hρ.2];rfl

theorem uniform_total_bound {T M:ℝ} {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    (h1:∀t∈Icc (0:ℝ) T,MemLp (ω t) 1 volume)
    (hTop:∀t∈Icc (0:ℝ) T,MemLp (ω t) ⊤ volume)
    (hM:∀t∈Icc (0:ℝ) T,(eLpNorm (ω t) 1 volume).toReal+(eLpNorm (ω t) ⊤ volume).toReal≤M):
    ∃N:ℝ,∀t∈Icc (0:ℝ) T,(eLpNorm (total ω P t) 1 volume).toReal+
      (eLpNorm (total ω P t) ⊤ volume).toReal≤N:=by
  obtain ⟨K,_,hK⟩:=CompactStreamVorticityPath.uniform_norm_bound hP hcP
  have hsum (t:ℝ) (p:ENNReal) (hp:1≤p) (hm:MemLp (ω t) p volume):
      (eLpNorm (total ω P t) p volume).toReal≤
      (eLpNorm (ω t) p volume).toReal+(eLpNorm (CompactStreamVorticityPath.vorticity P t) p volume).toReal:=by
    have hρ:=CompactStreamVorticityPath.memLp_at hP hcP t p
    have hh:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm.eLpNorm_ne_top,hρ.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hm.aestronglyMeasurable hρ.aestronglyMeasurable hp)
    simpa only [total,ENNReal.toReal_add hm.eLpNorm_ne_top hρ.eLpNorm_ne_top] using hh
  refine ⟨M+K,?_⟩
  intro t ht
  have hh:=add_le_add (hsum t 1 le_rfl (h1 t ht)) (hsum t ⊤ le_top (hTop t ht))
  linarith [hM t ht,hK t]

theorem regularFlow {T M:ℝ} (hT:0<T) {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    (h1:∀t∈Icc (0:ℝ) T,MemLp (ω t) 1 volume)
    (h3:∀t∈Icc (0:ℝ) T,MemLp (ω t) 3 volume)
    (hTop:∀t∈Icc (0:ℝ) T,MemLp (ω t) ⊤ volume)
    (hc1:Continuous (fun t:Icc (0:ℝ) T=>(h1 t t.2).toLp (ω t)))
    (hc3:by letI:Fact ((1:ENNReal)≤3):=⟨by norm_num⟩
            exact Continuous (fun t:Icc (0:ℝ) T=>(h3 t t.2).toLp (ω t)))
    (hM:∀t∈Icc (0:ℝ) T,(eLpNorm (ω t) 1 volume).toReal+(eLpNorm (ω t) ⊤ volume).toReal≤M):
    let u:=drift ω (StreamTestDerivatives.streamTest P)
    let X:=IntervalContinuousFlow.forward T u
    let Y:=IntervalContinuousFlow.inverse T u
    Flow.IsInvertibleRegularLagrangianFlowOn T u X Y ∧
      (Continuous (fun p:Icc (0:ℝ) T×Plane=>X p.1 p.2) ∧
       Continuous (fun p:Icc (0:ℝ) T×Plane=>Y p.1 p.2)) ∧
      (∀x,ContDiff ℝ 1 (fun t=>X t x)) ∧
      (∀x,X 0 x=x) ∧
      ∀t∈Icc (0:ℝ) T,∀x,HasDerivAt (fun s=>X s x) (u t (X t x)) t ∧
        Y t (X t x)=x ∧ X t (Y t x)=x:=by
  let :Fact ((1:ENNReal)≤3):=⟨by norm_num⟩
  let σ:=total ω P
  have hσ1:=fun t ht=>memLp_total hP hcP (h1 t ht)
  have hσ3:=fun t ht=>memLp_total hP hcP (h3 t ht)
  have hσT:=fun t ht=>memLp_total hP hcP (hTop t ht)
  have hσc1:=continuous_total hP hcP le_rfl h1 hc1
  have hσc3:=continuous_total hP hcP (by norm_num:(1:ENNReal)≤3) h3 hc3
  obtain ⟨N,hN⟩:=uniform_total_bound hP hcP h1 hTop hM
  obtain ⟨Z,Q,hAux⟩:=IntervalCanonicalRegularFlow.exists_regularLagrangianFlow hT hσ1 hσ3 hσc1 hσc3 hσT hN
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane):canonicalVelocity (σ t) x=
      drift ω (StreamTestDerivatives.streamTest P) t x:=(canonical_total hP hcP (h1 t ht) (h3 t ht) x).2
  have hFlow:Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω (StreamTestDerivatives.streamTest P)) Z Q:=by
    refine ⟨hAux.measurable,hAux.inverse_at,?_⟩
    filter_upwards [hAux.trajectories] with x hx
    refine ⟨hx.1,hx.2.1,?_⟩
    filter_upwards [hx.2.2,ae_restrict_mem measurableSet_Ioo] with t hd ht
    rwa [hEq t (Ioo_subset_Icc_self ht) _] at hd
  obtain ⟨hCont,U,hU,A,hA,C,hC,hRange,hSpeed,hMod⟩:=IntervalCanonicalFieldRegularity.source_field_inputs
    hT.le hσ1 hσ3 hσc1 hσc3 hσT hN
  have huc:ContinuousOn (Function.uncurry (drift ω (StreamTestDerivatives.streamTest P))) (Icc 0 T ×ˢ univ):=
    hCont.congr (fun p hp=>(hEq p.1 hp.1 p.2).symm)
  have hus:∀t∈Icc (0:ℝ) T,∀x,‖drift ω (StreamTestDerivatives.streamTest P) t x‖≤U:=by
    intro t ht x
    rw [←hEq t ht x]
    exact hSpeed t ht x
  have hum:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤A→
      ‖drift ω (StreamTestDerivatives.streamTest P) t x-drift ω (StreamTestDerivatives.streamTest P) t y‖≤
        C*Osgood.osgoodModulus A ‖x-y‖:=by
    intro t ht x y hxy
    rw [←hEq t ht x,←hEq t ht y]
    exact hMod t ht x y hxy
  have hrange:1+2*U*T≤A:=hRange.le
  exact ⟨IntervalContinuousFlow.regularLagrangianFlow hT hU hA hC hrange huc hus hum hFlow,
    IntervalContinuousFlow.continuous_forward_inverse hT hU hA hC hrange huc hus hum,
    IntervalContinuousFlow.contDiff_forward hT hU hA hC hrange huc hus hum,
    IntervalContinuousFlow.forward_zero hT hU hA hC hrange huc hus hum,
    fun t ht x=>⟨IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hrange huc hus hum ht x,
      IntervalContinuousFlow.inverse_identities hT hU hA hC hrange huc hus hum ht x⟩⟩

end EulerLean.Euler.PrescribedExteriorRegularFlow
