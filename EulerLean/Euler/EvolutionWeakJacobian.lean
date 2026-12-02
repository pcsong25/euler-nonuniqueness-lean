import EulerLean.Euler.FiniteEulerWeakJacobian
import EulerLean.Euler.WeightedLpInterpolation

/-!
# Actual retained joint Sobolev gradients of the SAME Euler evolution

Source PDF65, retained bounded speed and L-infinity-time/Lq spatial gradient
of the compactness limit. A genuine Lagrangian Euler evolution at q>=3 has
actual strong L1/Lq vorticity paths. The proved weighted interpolation gives
its true strong L2 VORTICITY path, without assuming compact support or global
L2 VELOCITY. The actual physical L2 Riesz-gradient operator acts on that path.
The audited joint-representative construction supplies ONE globally strongly
measurable tensor field with EVERY-time spatial section agreement.

Actual origin-including canonical weak-gradient calibration, genuine tested
integrabilities and the given evolution's actual AE canonical identity then
prove that tensor is the weak Jacobian of the SAME velocity. Every-time Lq
membership and a uniform initial-q norm bound are DERIVED from the actual
finite-q operator bound and true MP transport, before norm toReal is used.
The joint raw norm formula gives genuine time measurability and L1 cost.
No desired derivative, joint-selection regularity, velocity L2, source
carrier or uniform vorticity-infinity certificate is supplied.

The actual initial L1/Lq memberships are derived from the AE trace. Canonical
bounds and exact norm transport also give the SAME velocity's genuine
spacetime L-infinity membership and finite-q speed bound, using the audited
measurable-modification/Fubini bridge rather than a per-time AE shortcut.
Generic arbitrary-Sobolev flow existence and a full named Lemma6.3 package
remain separate; no new velocity/vorticity representative is selected.
-/

noncomputable section
namespace EulerLean.Euler.EvolutionWeakJacobian
open Set Filter MeasureTheory RieszGradientL2 CanonicalWeakGradient
open scoped ENNReal Topology
abbrev Time:=Icc (0:ℝ) 1
abbrev Jacobian:=Plane→L[ℝ]Plane

variable {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}

theorem strongLp_two (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν) :
    StrongLpPath e.vorticity 2 (by norm_num) volume := by
  simpa only [ENNReal.ofReal_ofNat] using
    e.vorticity_l1.interpolate_one (by norm_num : (1:ℝ)<2) (by linarith : (2:ℝ)≤q) e.vorticity_lp

theorem weakJacobian_field_congr_ae {u v:Plane→Plane} {J:Plane→Jacobian}
    (h:IsWeakJacobian u J) (he:u=ᵐ[volume]v) : IsWeakJacobian v J := by
  intro ψ hψ hcψ w
  obtain ⟨hJ,hU,hi⟩:=h ψ hψ hcψ w
  have htest:(fun x↦fderiv ℝ ψ x w • u x)=ᵐ[volume](fun x↦fderiv ℝ ψ x w • v x):=by
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨hJ,hU.congr htest,?_⟩
  rw [hi,integral_congr_ae htest]

def jacobianClass (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν) (t:Time) : OperatorL2 :=
  operator (((strongLp_two hq e).memLp t t.property).toLp (e.vorticity t))

theorem continuous_jacobianClass (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν) :
    Continuous (jacobianClass hq e) := operator.continuous.comp (strongLp_two hq e).continuous

theorem exists_joint_jacobian (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν) :
    ∃J:ℝ→Plane→Jacobian,StronglyMeasurable (Function.uncurry J) ∧
      (∀t (ht:t∈Icc (0:ℝ) 1),
        (J t=ᵐ[volume](jacobianClass hq e ⟨t,ht⟩:Plane→Jacobian)) ∧
        IsWeakJacobian (e.velocity t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal≤
          RieszLpBounds.largeQConstant*q*(eLpNorm ν (ENNReal.ofReal q) volume).toReal) ∧
      Integrable (fun t↦(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
        (volume.restrict (Icc (0:ℝ) 1)) ∧
      (∫t in Icc (0:ℝ) 1,(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)≤
        RieszLpBounds.largeQConstant*q*(eLpNorm ν (ENNReal.ofReal q) volume).toReal := by
  obtain ⟨U,hU,hsection⟩:=(continuous_jacobianClass hq e).stronglyMeasurable
    |>.exists_stronglyMeasurable_jointLpRepresentative
  let J (t:ℝ) (x:Plane):Jacobian:=U (projIcc 0 1 zero_le_one t,x)
  have hJ:StronglyMeasurable (Function.uncurry J):=
    hU.comp_measurable (((continuous_projIcc (h:=zero_le_one)).measurable.comp measurable_fst).prodMk measurable_snd)
  have hJeq (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      J t=ᵐ[volume](jacobianClass hq e ⟨t,ht⟩:Plane→Jacobian):=by
    simpa only [J,projIcc_of_mem zero_le_one ht] using hsection ⟨t,ht⟩
  have hν1:MemLp ν 1 volume:=(memLp_congr_ae e.initialVorticity).mp
    (e.vorticity_l1.memLp 0 ⟨le_rfl,zero_le_one⟩)
  have hproperties (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      IsWeakJacobian (e.velocity t) (J t) ∧ MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal≤
          RieszLpBounds.largeQConstant*q*(eLpNorm ν (ENNReal.ofReal q) volume).toReal:=by
    have hω1:=e.vorticity_l1.memLp t ht
    have hωq:=e.vorticity_lp.memLp t ht
    have hg:=canonical_weak_jacobian_linear_bound hq hω1 hωq
    have hrep:J t=ᵐ[volume](applyFunction (SmoothL1LqApproximation.memLp_two (by linarith) hω1 hωq)
        :Plane→Jacobian):=hJeq t ht
    have hfield:e.velocity t=ᵐ[volume]canonicalVelocity (e.vorticity t):=
      (e.canonical t ht).mono (fun _ hx↦hx.2)
    refine ⟨?_,hg.2.1.ae_eq hrep.symm,?_⟩
    · exact FiniteEulerWeakJacobian.weakJacobian_congr_ae
        (weakJacobian_field_congr_ae hg.1 hfield.symm) hrep.symm
    · rw [eLpNorm_congr_ae hrep]
      exact hg.2.2.trans_eq (by rw [Invariants.eLpNorm_at_every_time
        e.regularLagrangianFlow e.exactTransport hν1.aestronglyMeasurable (ENNReal.ofReal q) t ht])
  let C:ℝ:=RieszLpBounds.largeQConstant*q*(eLpNorm ν (ENNReal.ofReal q) volume).toReal
  have hC:0≤C:=by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)) ENNReal.toReal_nonneg
  have hm:AEStronglyMeasurable (fun t↦(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0:ℝ) 1)):=
    (FiniteEulerWeakJacobian.measurable_section_norm hJ
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0<q))) ENNReal.ofReal_ne_top).aestronglyMeasurable
  have hb:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
      ‖(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal‖≤C:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (hproperties t ht).2.2
  have hi:Integrable (fun t↦(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0:ℝ) 1)):=(integrable_const C).mono' hm hb
  refine ⟨J,hJ,fun t ht↦⟨hJeq t ht,hproperties t ht⟩,hi,?_⟩
  calc
    _ ≤ ∫_t in Icc (0:ℝ) 1,C:=integral_mono_ae hi (integrable_const C) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hproperties t ht).2.2)
    _ = _:=by simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul,C]


theorem initial_memLp (e:LagrangianEulerEvolution q hq₁ ν) :
    MemLp ν 1 volume ∧ MemLp ν (ENNReal.ofReal q) volume :=
  ⟨(memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl,zero_le_one⟩),
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_lp.memLp 0 ⟨le_rfl,zero_le_one⟩)⟩

theorem velocity_bound_at (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    ∀ᵐ x ∂volume,‖e.velocity t x‖≤canonicalVelocityBoundConstant q*
      ((eLpNorm ν 1 volume).toReal+(eLpNorm ν (ENNReal.ofReal q) volume).toReal) := by
  have hN1:=Invariants.memLp_and_eLpNorm_at_every_time e.regularLagrangianFlow
    e.exactTransport (initial_memLp e).1 t ht
  have hNq:=Invariants.memLp_and_eLpNorm_at_every_time e.regularLagrangianFlow
    e.exactTransport (initial_memLp e).2 t ht
  filter_upwards [e.canonical t ht] with x hx
  rw [hx.2]
  exact norm_canonicalVelocity_le_of_norms_le (by linarith : 2<q) hN1.1 hNq.1
    (by rw [hN1.2,hNq.2]) x

theorem bounded_velocity (hq:3≤q) (e:LagrangianEulerEvolution q hq₁ ν) :
    MemLp (Function.uncurry e.velocity) ⊤ WeakEquation.spacetimeVolume ∧
      ∀ᵐ p ∂WeakEquation.spacetimeVolume,‖e.velocity p.1 p.2‖≤canonicalVelocityBoundConstant q*
        ((eLpNorm ν 1 volume).toReal+(eLpNorm ν (ENNReal.ofReal q) volume).toReal) := by
  have hb:=Flow.ae_spacetime_bound_of_ae_slices e.velocity_measurable (fun t ht↦velocity_bound_at hq e ht)
  have hs:∀ᵐ p ∂WeakEquation.spacetimeVolume,‖e.velocity p.1 p.2‖≤canonicalVelocityBoundConstant q*
      ((eLpNorm ν 1 volume).toReal+(eLpNorm ν (ENNReal.ofReal q) volume).toReal):=by
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod]
  exact ⟨memLp_top_of_bound e.velocity_measurable _ hs,hs⟩

end EulerLean.Euler.EvolutionWeakJacobian
