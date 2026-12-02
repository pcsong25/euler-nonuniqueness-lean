import EulerLean.Euler.SelectedStrongTransport
import EulerLean.Euler.LocalL2Representative
import EulerLean.Euler.WeakEulerAE

/-!
# EVERY selected local-L2 limit retains its ORIGINAL AE measurable velocity

Source PDF65–67, the selected-limit part of Lemma6.5. Uniform local-L2
convergence makes the given U's quotient paths continuous on every ball.
A genuine compatible local selection gives a joint strongly measurable v
agreeing with U at EVERY closed time. Actual measurable modifications and
reverse Fubini prove spacetime equality before the SAME pressure's weak
Euler equation is transferred to v. No strong-measurability premise on U
and no per-time-AE-to-joint shortcut is used.

The actual fixed-fields transport construction is then applied to v on the
ARBITRARY already supplied subsequence. Genuine MP spacetime pullback
transfers the resulting flow's ODE back to the ORIGINAL U on ONE common
conull label set. Only the velocity field of the evolution is cloned back;
its pressure, vorticity, forward and inverse maps remain LITERAL. Every-time
canonicality uses the proved every-time section equality, including endpoints.

The final theorem derives actual strong L1/Lq vorticity convergence,
inverse convergence, inverse composition, renormalized transport, initially
finite norm conservation and integrable Casimirs for SAME U/P, with no new
subsequence or limiting-flow/strong-transport premise. It also identifies
ANY genuine spacetime-L2 weak class of the ORIGINAL selected vorticities.
Identification of an arbitrary separately specified source weak-vorticity
function will use actual canonical injectivity; it is not assumed here.
Generic arbitrary-Sobolev-flow existence and the exact main nonuniqueness
theorem remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.SelectedAETransport
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

theorem uniformLocal_congr_limit {fn:ℕ→ℝ→Plane→Plane} {U v:ℝ→Plane→Plane}
    (h:UniformStrongLocalL2Convergence fn U) (he:∀t,t∈Icc (0:ℝ) 1 → U t=ᵐ[volume]v t) :
    UniformStrongLocalL2Convergence fn v := by
  intro r hr
  let hv:StrongLpPath v 2 (by norm_num) (volume.restrict (Metric.ball (0:Plane) r)):=
    (h r hr).limit_path.congr_ae (fun t ht↦(he t ht).filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨(h r hr).sequence_path,hv,?_⟩
  intro ε hε
  filter_upwards [(h r hr).uniform ε hε] with n hn
  intro t ht
  have hEq:((h r hr).limit_path.memLp t ht).toLp (U t)=(hv.memLp t ht).toLp (v t):=
    MemLp.toLp_congr _ _ ((he t ht).filter_mono (ae_mono Measure.restrict_le_self))
  rw [←hEq]
  exact hn t ht

def changeVelocity {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ ν) {U:ℝ→Plane→Plane}
    (hum:AEStronglyMeasurable (Function.uncurry U) WeakEquation.spacetimeVolume)
    (he:∀t,t∈Icc (0:ℝ) 1 → e.velocity t=ᵐ[volume]U t) :
    LagrangianEulerEvolution q hq₁ ν := by
  have heprod:=Flow.ae_spacetime_eq_of_ae_slices e.velocity_measurable hum he
  refine {e with
    velocity := U
    velocity_measurable := hum
    canonical := ?_
    regularLagrangianFlow := e.regularLagrangianFlow.congr_velocity heprod
    weakEuler := e.weakEuler.congr_velocity heprod}
  intro t ht
  filter_upwards [e.canonical t ht,he t ht] with x hx hex
  exact ⟨hx.1,hex.symm.trans hx.2⟩

theorem changeVelocity_fields {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ ν) {U:ℝ→Plane→Plane}
    (hum:AEStronglyMeasurable (Function.uncurry U) WeakEquation.spacetimeVolume)
    (he:∀t,t∈Icc (0:ℝ) 1 → e.velocity t=ᵐ[volume]U t) :
    (changeVelocity e hum he).velocity=U ∧ (changeVelocity e hum he).pressure=e.pressure ∧
      (changeVelocity e hum he).vorticity=e.vorticity ∧ (changeVelocity e hum he).flow=e.flow ∧
      (changeVelocity e hum he).inverseFlow=e.inverseFlow := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem exists_same_fields {B:Type*} {q:ℝ} {hq₁:1<q} (hq:3≤q)
    (data:B→ℕ→Plane→ℝ) (e:∀b n,LagrangianEulerEvolution q hq₁ (data b n))
    (hTop:∀b n,MemLp (data b n) ⊤ volume) {R M:ℝ}
    (hsupport:∀b n,tsupport (data b n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀b n,(eLpNorm (data b n) 1 volume).toReal+(eLpNorm (data b n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν:B→Plane→ℝ) (hInit1:∀b,InitialLpConvergence (data b) (ν b) 1 le_rfl)
    (hInitq:∀b,InitialLpConvergence (data b) (ν b) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {σ:ℕ→ℕ} (hσ:StrictMono σ) (U:B→ℝ→Plane→Plane) (P:B→ℝ→Plane→ℝ)
    (hum:∀b,AEStronglyMeasurable (Function.uncurry (U b)) WeakEquation.spacetimeVolume)
    (hconv:∀b,UniformStrongLocalL2Convergence (fun n↦(e b (σ n)).velocity) (U b))
    (hP:∀b,WeakEquation.IsWeakEuler (U b) (P b)) :
    ∃limit:∀b,LagrangianEulerEvolution q hq₁ (ν b),
      (∀b,(limit b).velocity=U b ∧ (limit b).pressure=P b) ∧
      (∀b,Theorem12EvolutionConclusions (limit b)) ∧
      (∀b,UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity) (limit b).vorticity 1 le_rfl volume ∧
        UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity) (limit b).vorticity
          (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume) ∧
      (∀b,UniformLocalInverseConvergence (fun n↦(e b (σ n)).inverseFlow) (limit b).inverseFlow) ∧
      (∀b t,t∈Icc (0:ℝ) 1 → (limit b).vorticity t=ᵐ[volume](fun x↦ν b ((limit b).inverseFlow t x))) ∧
      ∀b (w:Lp ℝ 2 WeakEquation.spacetimeVolume),
        (∀f:Lp ℝ 2 WeakEquation.spacetimeVolume,
          Tendsto (fun n↦inner ℝ (SelectedStrongTransport.spacetimeClass hq (e b (σ n))) f) atTop (𝓝 (inner ℝ w f))) →
        ∃hΩ:MemLp (Function.uncurry (limit b).vorticity) 2 WeakEquation.spacetimeVolume,
          w=hΩ.toLp (Function.uncurry (limit b).vorticity) ∧
            (w:ℝ×Plane→ℝ)=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry (limit b).vorticity := by
  choose v hvm hv using fun b↦LocalL2Representative.exists_stronglyMeasurable
    (fun r hr↦(hconv b r hr).limit_path)
  have heprod (b:B):Function.uncurry (U b)=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry (v b):=
    Flow.ae_spacetime_eq_of_ae_slices (hum b) (hvm b).aestronglyMeasurable (hv b)
  obtain ⟨ev,hfields,hprops,hStrong,hInv,hComp,hWeak⟩:=SelectedStrongTransport.exists_same_fields
    hq data e hTop hsupport hM ν hInit1 hInitq hσ v P hvm
    (fun b↦uniformLocal_congr_limit (hconv b) (hv b)) (fun b↦(hP b).congr_velocity (heprod b))
  have he (b:B) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):(ev b).velocity t=ᵐ[volume]U b t:=by
    rw [(hfields b).1]
    exact (hv b t ht).symm
  let limit:=fun b↦changeVelocity (ev b) (hum b) (he b)
  refine ⟨limit,fun b↦⟨rfl,(hfields b).2⟩,?_,hStrong,hInv,hComp,hWeak⟩
  exact fun b↦(limit b).theorem12Conclusions_of_strongLq (by linarith) (limit b).vorticity_lp

end EulerLean.Euler.SelectedAETransport
