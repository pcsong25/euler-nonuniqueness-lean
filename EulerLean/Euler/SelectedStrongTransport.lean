import EulerLean.Euler.SourceVelocityCompactness

/-!
# Strong exact transport for EVERY already selected velocity limit

Source PDF66–67, Lemma6.5. The finite family consists of arbitrary original
bounded-data Lagrangian Euler evolutions with the source common support,
initial L1/Lq bound and strong initial convergence. An ARBITRARY strict
subsequence and its actual uniform local-L2 velocity limit U are fixed.
The supplied weak Euler identity for U and P is the legitimate preceding
compactness output, not a transport or flow certificate. The chosen U is
explicitly globally strongly measurable, as in the actual selected-field
constructor; extension to an arbitrary merely AE measurable stored
representative is a separate congruence obligation.

No new subsequence is extracted. Actual bounded-class uniqueness transfers
the original finite fields to genuine constructed models. Their actual
quotient convergence discharges the fixed-fields flow/transport constructor.
The resulting evolution has LITERALLY the SAME U and P, genuine strong
L1/Lq convergence, actual inverse convergence/composition, renormalized
transport, every initially finite norm and every integrable Casimir.
Neither strong vorticity nor a limiting RLF is an input of exists_same_fields.

The original vorticities have genuine spacetime-L2 membership derived from
strong L1/Lq interpolation and raw product Tonelli. ANY genuine spacetime-L2
weak class of that SAME selected original sequence is identified with the
transported representative. Slice equality is transferred to spacetime only
after genuine measurable modifications and reverse Fubini. This is the
actual weak-class identification used by the finite compactness producer;
identification of an arbitrary separately specified Bochner weak-star
candidate is not silently assumed. No individual velocity-L2 or uniform
vorticity-infinity norm, pressure equality for finite evolutions, fixed
observable, new index sequence or desired strong-transport oracle is used.
The full generic Sobolev-flow lemma and main theorem remain separate.
-/

noncomputable section
namespace EulerLean.Euler.SelectedStrongTransport
open Set Filter MeasureTheory Compactness CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem spacetime_memLp {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ} (hq:3≤q)
    (e:LagrangianEulerEvolution q hq₁ ν) :
    MemLp (Function.uncurry e.vorticity) 2 WeakEquation.spacetimeVolume := by
  have hm:=e.vorticity_measurable
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hm ⊢
  exact LocalSpacetimeVelocityConvergence.memLp_prod_of_strong_path
    (EvolutionWeakJacobian.strongLp_two hq e) hm

def spacetimeClass {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ} (hq:3≤q)
    (e:LagrangianEulerEvolution q hq₁ ν) : Lp ℝ 2 WeakEquation.spacetimeVolume :=
  (spacetime_memLp hq e).toLp (Function.uncurry e.vorticity)

theorem weak_class_eq {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (h1:∀n,MemLp (data n) 1 volume) (hTop:∀n,MemLp (data n) ⊤ volume) {R M:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    {Ω:ℝ→Plane→ℝ} (hΩm:AEStronglyMeasurable (Function.uncurry Ω) WeakEquation.spacetimeVolume)
    (hStrong1:UniformStrongLpConvergence (fun n↦(e n).vorticity) Ω 1 le_rfl volume)
    (hStrongq:UniformStrongLpConvergence (fun n↦(e n).vorticity) Ω
      (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume)
    {w:Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak:∀f:Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n↦inner ℝ (spacetimeClass hq (e n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∃hΩ:MemLp (Function.uncurry Ω) 2 WeakEquation.spacetimeVolume,
      w=hΩ.toLp (Function.uncurry Ω) ∧
        (w:ℝ×Plane→ℝ)=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry Ω := by
  have hs (n:ℕ) (x:Plane) (hx:x∉Metric.closedBall (0:Plane) R):data n x=0:=
    image_eq_zero_of_notMem_tsupport (fun hh↦hx (hsupport n hh))
  obtain ⟨X,hX,P,hP,hω,hu,hF,hY⟩:=BoundedEvolutionFactory.exists_family e h1 hTop hsupport
  have heq (n:ℕ):Function.uncurry (e n).vorticity=ᵐ[WeakEquation.spacetimeVolume]
      Function.uncurry (BoundedEulerTransport.vorticity (data n) R (X n)):=by
    have hfm:=(e n).vorticity_measurable
    have hgm:=BoundedEulerTransport.vorticity_measurable (h1 n) (hTop n) (hs n) (hX n)
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hfm hgm ⊢
    apply CanonicalWeakVelocityIdentification.ae_eq_of_ae_slices hfm hgm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hω n t (Ioo_subset_Icc_self ht)
  have hclass (n:ℕ):spacetimeClass hq (e n)=SpacetimeVorticityL2.spacetimeClass
      (h1 n) (hTop n) (hs n) (hX n):=MemLp.toLp_congr _ _ (heq n)
  exact StrongTransportWeakVorticityIdentification.weak_class_eq hq h1 hTop hs hX hM
    (hStrong1.congr_sequence hω) (hStrongq.congr_sequence hω) hΩm
    (fun f↦by simpa only [hclass] using hweak f)

theorem exists_same_fields {B:Type*} {q:ℝ} {hq₁:1<q} (hq:3≤q)
    (data:B→ℕ→Plane→ℝ) (e:∀b n,LagrangianEulerEvolution q hq₁ (data b n))
    (hTop:∀b n,MemLp (data b n) ⊤ volume) {R M:ℝ}
    (hsupport:∀b n,tsupport (data b n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀b n,(eLpNorm (data b n) 1 volume).toReal+(eLpNorm (data b n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν:B→Plane→ℝ) (hInit1:∀b,InitialLpConvergence (data b) (ν b) 1 le_rfl)
    (hInitq:∀b,InitialLpConvergence (data b) (ν b) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {σ:ℕ→ℕ} (hσ:StrictMono σ) (U:B→ℝ→Plane→Plane) (P:B→ℝ→Plane→ℝ)
    (hum:∀b,StronglyMeasurable (Function.uncurry (U b)))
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
          Tendsto (fun n↦inner ℝ (spacetimeClass hq (e b (σ n))) f) atTop (𝓝 (inner ℝ w f))) →
        ∃hΩ:MemLp (Function.uncurry (limit b).vorticity) 2 WeakEquation.spacetimeVolume,
          w=hΩ.toLp (Function.uncurry (limit b).vorticity) ∧
            (w:ℝ×Plane→ℝ)=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry (limit b).vorticity := by
  have h1 (b:B) (n:ℕ):=(hInit1 b).sequence_memLp n
  have hs (b:B) (n:ℕ) (x:Plane) (hx:x∉Metric.closedBall (0:Plane) R):data b n x=0:=
    image_eq_zero_of_notMem_tsupport (fun hh↦hx (hsupport b n hh))
  obtain ⟨X,hX,Pmodel,hPm,hω,hvel,hF,hY⟩:=BoundedEvolutionFactory.exists_family
    (fun i:B×ℕ↦e i.1 i.2) (fun i↦h1 i.1 i.2) (fun i↦hTop i.1 i.2) (fun i↦hsupport i.1 i.2)
  have hU (b:B):StrongLocalL2Path (U b):=fun r hr↦(hconv b r hr).limit_path
  have hClass (b:B) (r:ℝ) (hr:0<r):TendstoUniformly
      (fun n t↦fieldClass (h1 b (σ n)) (hTop b (σ n)) (hs b (σ n)) (hX (b,σ n)) r hr t)
      (fun t:Time↦((hU b r hr).memLp t t.2).toLp (U b t)) atTop:=
    ((hconv b).congr_sequence (fun n t ht↦hvel (b,σ n) t ht) r hr).tendstoUniformly
  have heach (b:B):=FiniteEulerLimitEvolution.exists_fixed_fields hq
    (fun n↦h1 b (σ n)) (fun n↦hTop b (σ n)) (fun n↦hs b (σ n))
    (fun n↦hX (b,σ n)) (fun n↦hM b (σ n)) (hU b) (hum b) (hClass b)
    (FiniteEulerLimitEvolution.initial_subsequence (hInit1 b) hσ)
    (FiniteEulerLimitEvolution.initial_subsequence (hInitq b) hσ) (hP b)
  choose limit hvelLimit hpressure hStrong1 hStrongq hInv using heach
  have hOrig1 (b:B):= (hStrong1 b).congr_sequence (fun n t ht↦(hω (b,σ n) t ht).symm)
  have hOrigq (b:B):= (hStrongq b).congr_sequence (fun n t ht↦(hω (b,σ n) t ht).symm)
  refine ⟨limit,fun b↦⟨hvelLimit b,hpressure b⟩,?_,fun b↦⟨hOrig1 b,hOrigq b⟩,?_,?_,?_⟩
  · exact fun b↦(limit b).theorem12Conclusions_of_strongLq (by linarith) (limit b).vorticity_lp
  · exact fun b↦(hInv b).congr_ae (fun n t ht↦(hY (b,σ n) t ht).symm) (fun _ _↦EventuallyEq.rfl)
  · exact fun b↦(Flow.exactTransport_iff_eulerian (limit b).regularLagrangianFlow.inverse_at).mp (limit b).exactTransport
  · intro b w hw
    exact weak_class_eq hq (fun n↦e b (σ n)) (fun n↦h1 b (σ n)) (fun n↦hTop b (σ n))
      (fun n↦hsupport b (σ n)) (fun n↦hM b (σ n)) (limit b).vorticity_measurable (hOrig1 b) (hOrigq b) hw

end EulerLean.Euler.SelectedStrongTransport
