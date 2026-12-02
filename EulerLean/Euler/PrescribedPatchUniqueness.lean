import EulerLean.Euler.PrescribedPatchRateBound
import EulerLean.Euler.PowerOsgoodEnvelope
import EulerLean.Euler.UniformBoundedLp
import EulerLean.Euler.CanonicalVelocityInjectivity

/-!
# Actual unit-interval uniqueness with one prescribed compact exterior

Source PDF86–87, identification of an analytic patch with the transported
patch before the source centroid derivative hypothesis may be applied.
Two actual canonical-plus-exterior RLFs transport the SAME real bounded
compact L1 datum on [0,1]. The exterior is the actual spatial stream of
one smooth compact spacetime scalar. The final theorem assumes ONLY
these actual flows, exact transport, initial memberships/support, joint
density measurability and the actual stream data. It derives EVERY-time
AE equality of the original densities and EVERY-point equality of their
canonical self-velocities. No desired equation, energy law, work estimate,
current membership/carrier, uniform gradient, convergence, continuity or
uniqueness certificate is supplied.

The compact joint derivative yields a genuine global spatial exterior
bound. MP invariance yields the uniform relative velocity top norm and a
q-independent vorticity bound. The actual linear-q canonical CZ estimate
and the proved original-gradient rate identity therefore give a genuine
family of energy derivative bounds for EVERY finite q>=3. The exterior
work is controlled by A times the actual relative energy, retaining the
ORIGINAL exterior derivative rather than a cutoff-curl norm.

A true scalar C1 primitive of the clamped continuous actual rate agrees
with the original physical energy at EVERY closed time by its already
proved FTC. This gives actual endpoint derivatives for the EXTENSION;
no two-sided endpoint derivative of the raw outside-slab energy is used.
Compact-time energy boundedness supplies the comparison scale. The
proved q optimization and Osgood theorem force energy zero from the true
zero initial primitive. Genuine relative L2 finiteness precedes conversion
from the zero real norm to an AE zero field. The physical curl theorem
then identifies the original vorticities; no inverse-curl oracle is used.

The cutoff exterior may have nonzero curl away from the physical tube,
and neither individual canonical self-velocity is globally L2. Constants
may depend on the fixed initial datum and exterior extension, as allowed
in this uniqueness step. This is the unit-interval actual-flow statement;
arbitrary physical intervals, actual analytic-contour transport and the
full uniform/difference conclusions of Lemma3.4 remain separate. No
private proof is imported or adapted in this file.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchUniqueness
open Set Filter MeasureTheory PrescribedPatchWeakTransport PrescribedPatchEnergyGradient
open scoped Topology ENNReal

theorem exterior_derivative_bound {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P):
    ∃A:ℝ,0≤A ∧ ∀t x,‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x‖≤A:=by
  let V:=StreamTestDerivatives.streamTest P
  have hV:ContDiff ℝ (⊤:ℕ∞) V:=StreamTestDerivatives.contDiff_streamTest hP
  have hcV:HasCompactSupport V:=hcP.of_isClosed_subset (isClosed_tsupport V)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  obtain ⟨A,hA⟩:=(hcV.fderiv ℝ).exists_bound_of_continuous (contDiff_infty_iff_fderiv.mp hV).2.continuous
  have hA0:0≤A:=(norm_nonneg (fderiv ℝ V (0,0))).trans (hA (0,0))
  refine ⟨A,hA0,?_⟩
  intro t x
  have he:fderiv ℝ (fun y=>V (t,y)) x=(fderiv ℝ V (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane):=
    ((hV.differentiable (by simp) (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  change ‖fderiv ℝ (fun y=>V (t,y)) x‖≤A
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ V (t,x)‖*‖ContinuousLinearMap.inr ℝ ℝ Plane‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ V (t,x)‖:=by rw [ContinuousLinearMap.norm_inr,mul_one]
    _ ≤ A:=hA (t,x)

theorem relative_top_bound {ω₁ ω₂:ℝ→Plane→ℝ} {ν:Plane→ℝ} {V:ℝ×Plane→Plane}
    {X₁ Y₁ X₂ Y₂:ℝ→Plane→Plane}
    (hflow₁:Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂:Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁:Flow.ExactTransport ω₁ ν X₁) (htransport₂:Flow.ExactTransport ω₂ ν X₂)
    (h1:MemLp ν 1 volume) (hTop:MemLp ν ⊤ volume):
    ∃W:ℝ,0≤W ∧ ∀t∈Icc (0:ℝ) 1,
      (eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume).toReal≤W:=by
  let U:ℝ:=(2*Real.pi+1)*((eLpNorm ν 1 volume).toReal+(eLpNorm ν ⊤ volume).toReal)
  have hU:0≤U:=by dsimp only [U];positivity
  refine ⟨2*U,by positivity,?_⟩
  intro t ht
  have h₁1:=Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht
  have h₁T:=Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht
  have h₂1:=Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht
  have h₂T:=Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht
  have hb₁:∀x,‖canonicalVelocity (ω₁ t) x‖≤U:=norm_canonicalVelocity_le_uniform_one_top
    h₁1.1 h₁T.1 (by rw [h₁1.2,h₁T.2])
  have hb₂:∀x,‖canonicalVelocity (ω₂ t) x‖≤U:=norm_canonicalVelocity_le_uniform_one_top
    h₂1.1 h₂T.1 (by rw [h₂1.2,h₂T.2])
  have hraw:eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume≤ENNReal.ofReal (2*U):=by
    simpa using eLpNorm_le_of_ae_bound (p:=⊤) (μ:=(volume:Measure Plane)) (C:=2*U)
      (f:=fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
      (Eventually.of_forall fun x=>(norm_sub_le (canonicalVelocity (ω₁ t) x)
        (canonicalVelocity (ω₂ t) x)).trans (by linarith [hb₁ x,hb₂ x]))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw).trans_eq (ENNReal.toReal_ofReal (by positivity))

lemma energy_le_product {E B q:ℝ} (hE:0≤E) (hEB:E≤B) (hq:1<q):
    E≤E^(1-1/q)*B^(1/q):=by
  have hq0:0<q:=lt_trans zero_lt_one hq
  rcases hE.eq_or_lt with rfl|hE
  · positivity
  · calc
      _ = E^(1-1/q)*E^(1/q):=by rw [←Real.rpow_add hE,sub_add_cancel,Real.rpow_one]
      _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE.le hEB (by positivity)) (by positivity)

lemma power_rate_of_split {N T E B A C q v:ℝ}
    (hN:0≤N) (hT:0≤T) (hA:0≤A) (hC:0≤C) (hq:3≤q)
    (hE:E=N^2) (hEB:E≤B) (hTB:T^2≤B)
    (hv:|v|≤2*(C*q*N^(2-2/q)*T^(2/q)+A*E)):
    |v|≤(2*(C+A))*q*E^(1-1/q)*B^(1/q):=by
  have hq1:1<q:=lt_of_lt_of_le (by norm_num:(1:ℝ)<3) hq
  have hq0:0<q:=lt_trans zero_lt_one hq1
  have hE0:0≤E:=hE.symm ▸ sq_nonneg N
  have hB0:0≤B:=hE0.trans hEB
  have hNpow:N^(2-2/q)=E^(1-1/q):=by
    rw [hE,←Real.rpow_natCast_mul hN 2]
    congr 1
    norm_num
    ring
  have hTpow:T^(2/q)≤B^(1/q):=by
    have he:T^(2/q)=(T^2)^(1/q):=by
      rw [←Real.rpow_natCast_mul hT 2]
      congr 1
      norm_num
      ring
    rw [he]
    exact Real.rpow_le_rpow (sq_nonneg T) hTB (by positivity)
  have hAE:A*E≤A*(E^(1-1/q)*B^(1/q)):=
    mul_le_mul_of_nonneg_left (energy_le_product hE0 hEB hq1) hA
  have hAq:A*(E^(1-1/q)*B^(1/q))≤A*q*(E^(1-1/q)*B^(1/q)):=
    mul_le_mul_of_nonneg_right (by nlinarith : A≤A*q) (by positivity)
  calc
    _ ≤ 2*(C*q*N^(2-2/q)*T^(2/q)+A*E):=hv
    _ ≤ 2*(C*q*E^(1-1/q)*B^(1/q)+A*q*(E^(1-1/q)*B^(1/q))):=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add _ (hAE.trans hAq)
      rw [hNpow]
      exact mul_le_mul_of_nonneg_left hTpow (by positivity)
    _ = _:=by ring

theorem uniform_rate_bound_of_flows {ω₁ ω₂:ℝ→Plane→ℝ} {ν:Plane→ℝ}
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂:ℝ→Plane→Plane}
    (hflow₁:Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂:Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁:Flow.ExactTransport ω₁ ν X₁) (htransport₂:Flow.ExactTransport ω₂ ν X₂)
    (h1:MemLp ν 1 volume) (hTop:MemLp ν ⊤ volume) (hc:HasCompactSupport ν):
    StrongLpPath (fun t x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 (by norm_num) volume ∧
    ∃A C W:ℝ,0≤A ∧ 0≤C ∧ 0≤W ∧
      (∀t∈Icc (0:ℝ) 1,(eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume).toReal≤W) ∧
      ∀t∈Icc (0:ℝ) 1,∀q:ℝ,3≤q→
        |rate ω₁ ω₂ P t|≤2*(C*q*
          (eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^(2-2/q)*
          (eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume).toReal^(2/q)+
          A*energy ω₁ ω₂ t):=by
  obtain ⟨A,hA,hDA⟩:=exterior_derivative_bound hP hcP
  obtain ⟨W,hW,hTW⟩:=relative_top_bound hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop
  let C:ℝ:=RieszLpBounds.largeQConstant*UniformBoundedLp.bound ν
  have hC:0≤C:=mul_nonneg RieszLpBounds.largeQConstant_pos.le (UniformBoundedLp.bound_pos ν).le
  let V:=StreamTestDerivatives.streamTest P
  have hV:ContDiff ℝ (⊤:ℕ∞) V:=StreamTestDerivatives.contDiff_streamTest hP
  have hcV:HasCompactSupport V:=hcP.of_isClosed_subset (isClosed_tsupport V)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  obtain ⟨hwp,_,⟨R,_,hS⟩,hmass⟩:=PrescribedPatchL2Path.relative_strongLp_two
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hV hcV
  refine ⟨hwp,A,C,W,hA,hC,hW,hTW,?_⟩
  intro t ht q hq
  have h₁1:=Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht
  have h₁T:=Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht
  have h₂1:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  have hJ:=UniformBoundedLp.canonical_gradient_bound h₁1.1 h₁T.1 q hq
  have hNν:UniformBoundedLp.bound (ω₁ t)=UniformBoundedLp.bound ν:=by
    unfold UniformBoundedLp.bound
    rw [h₁1.2,h₁T.2]
  rw [hNν] at hJ
  have hr:=PrescribedPatchRateBound.rate_bound_at hq hP hcP h₁1.1 h₁T.1 h₂1 h₂T
    (hmass t ht) (hS t ht).1 (hS t ht).2 (hDA t)
  calc
    _ ≤ _:=hr
    _ ≤ _:=by
      unfold energy
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hJ.2 (by positivity)

theorem zero_of_continuous_rate {e v:ℝ→ℝ} {B C:ℝ} (hB:0<B) (hC:0≤C)
    (hvc:ContinuousOn v (Icc (0:ℝ) 1))
    (hFTC:∀t∈Icc (0:ℝ) 1,e t=∫s in 0..t,v s)
    (hEB:∀t∈Icc (0:ℝ) 1,0≤e t ∧ e t≤B)
    (hv:∀t∈Icc (0:ℝ) 1,∀q:ℝ,3≤q→|v t|≤C*q*(e t)^(1-1/q)*B^(1/q)):
    ∀t∈Icc (0:ℝ) 1,e t=0:=by
  let V (s:ℝ):=v (projIcc 0 1 zero_le_one s)
  have hV:Continuous V:=(continuousOn_iff_continuous_domRestrict.mp hvc).comp
    (continuous_projIcc (h:=zero_le_one))
  have hVval (t:ℝ) (ht:t∈Icc (0:ℝ) 1):V t=v t:=by
    simp only [V,projIcc_of_mem zero_le_one ht]
  let E (t:ℝ):=∫s in 0..t,V s
  have hED (t:ℝ):HasDerivAt E (V t) t:=intervalIntegral.integral_hasDerivAt_right
    (hV.intervalIntegrable 0 t) hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hEval (t:ℝ) (ht:t∈Icc (0:ℝ) 1):E t=e t:=by
    rw [hFTC t ht]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hVval s ⟨hs.1,hs.2.trans ht.2⟩
  have hE0:E 0=0:=by simp only [E,intervalIntegral.integral_same]
  have hh:=PowerOsgoodEnvelope.eq_zero_of_power_derivative zero_le_one le_rfl hB hC hE0
    (fun t _=>hED t) (hV.intervalIntegrable 0 1)
    (fun t ht=>by rw [hEval t ht];exact hEB t ht)
    (fun t ht q hq=>by rw [hVval t ht,hEval t ht];exact hv t ht q hq)
  intro t ht
  exact (hEval t ht).symm.trans (hh t ht)

theorem energy_eq_zero_of_flows {ω₁ ω₂:ℝ→Plane→ℝ} {ν:Plane→ℝ}
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂:ℝ→Plane→Plane}
    (hflow₁:Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂:Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁:Flow.ExactTransport ω₁ ν X₁) (htransport₂:Flow.ExactTransport ω₂ ν X₂)
    (h1:MemLp ν 1 volume) (hTop:MemLp ν ⊤ volume) (hc:HasCompactSupport ν)
    (hω₁:AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂:AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume):
    ∀t∈Icc (0:ℝ) 1,energy ω₁ ω₂ t=0:=by
  have hEn:=energy_of_flows hP hcP hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  obtain ⟨_,A,C,W,hA,hC,hW,hTW,hRate⟩:=uniform_rate_bound_of_flows
    hP hcP hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc
  have hEc:ContinuousOn (energy ω₁ ω₂) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using hEn.1.continuousOn
  obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn hEc
  have hK0:0≤K:=(norm_nonneg (energy ω₁ ω₂ 0)).trans (hK 0 (by norm_num))
  let B:ℝ:=1+K+W^2
  have hB:0<B:=by dsimp only [B];positivity
  have hEB (t:ℝ) (ht:t∈Icc (0:ℝ) 1):0≤energy ω₁ ω₂ t ∧ energy ω₁ ω₂ t≤B:=by
    refine ⟨sq_nonneg _,?_⟩
    have hh:energy ω₁ ω₂ t≤K:=(le_abs_self _).trans (hK t ht)
    dsimp only [B]
    nlinarith [sq_nonneg W]
  apply zero_of_continuous_rate hB (by positivity:0≤2*(C+A)) hEn.2.1
    (fun t ht=>(hEn.2.2.2.2 t ht).2.2) hEB
  intro t ht q hq
  let w:=fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
  let N:ℝ:=(eLpNorm w 2 volume).toReal
  let T:ℝ:=(eLpNorm w ⊤ volume).toReal
  have hN:0≤N:=ENNReal.toReal_nonneg
  have hT:0≤T:=ENNReal.toReal_nonneg
  have hTB:T^2≤B:=by
    have hTW':T≤W:=hTW t ht
    have hh:T^2≤W^2:=pow_le_pow_left₀ hT hTW' 2
    dsimp only [B]
    nlinarith
  exact power_rate_of_split hN hT hA hC hq rfl (hEB t ht).2 hTB (hRate t ht q hq)

theorem density_eq_of_energy_zero {ω₁ ω₂:Plane→ℝ}
    (h₁1:MemLp ω₁ 1 volume) (h₁T:MemLp ω₁ ⊤ volume)
    (h₂1:MemLp ω₂ 1 volume) (h₂T:MemLp ω₂ ⊤ volume)
    (hw:MemLp (fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume)
    (hZero:(eLpNorm (fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume).toReal^2=0):
    ω₁=ᵐ[volume]ω₂ ∧ canonicalVelocity ω₁=canonicalVelocity ω₂:=by
  have hNorm:(eLpNorm (fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume).toReal=0:=
    sq_eq_zero_iff.mp hZero
  have hraw:eLpNorm (fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume=0:=
    ((ENNReal.toReal_eq_zero_iff _).mp hNorm).resolve_right hw.eLpNorm_ne_top
  have hwzero:(fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x)=ᵐ[volume]0:=
    (eLpNorm_eq_zero_iff hw.aestronglyMeasurable (by norm_num:(2:ENNReal)≠0)).mp hraw
  have hu:canonicalVelocity ω₁=ᵐ[volume]canonicalVelocity ω₂:=by
    filter_upwards [hwzero] with x hx
    exact sub_eq_zero.mp hx
  have h₁3:MemLp ω₁ (ENNReal.ofReal 3) volume:=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T (by norm_num:(1:ℝ)≤3)
  have h₂3:MemLp ω₂ (ENNReal.ofReal 3) volume:=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h₂1 h₂T (by norm_num:(1:ℝ)≤3)
  have hEq:=CanonicalVelocityInjectivity.canonical_ae_injective (q:=3) (by norm_num)
    h₁1 h₁3 h₂1 h₂3 hu
  refine ⟨hEq,?_⟩
  funext x
  change (∫y,ω₁ y • kernel (x-y))=(∫y,ω₂ y • kernel (x-y))
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  rw [hy]

theorem density_eq_of_flows {ω₁ ω₂:ℝ→Plane→ℝ} {ν:Plane→ℝ}
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂:ℝ→Plane→Plane}
    (hflow₁:Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂:Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁:Flow.ExactTransport ω₁ ν X₁) (htransport₂:Flow.ExactTransport ω₂ ν X₂)
    (h1:MemLp ν 1 volume) (hTop:MemLp ν ⊤ volume) (hc:HasCompactSupport ν)
    (hω₁:AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂:AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume):
    ∀t∈Icc (0:ℝ) 1,ω₁ t=ᵐ[volume]ω₂ t ∧ canonicalVelocity (ω₁ t)=canonicalVelocity (ω₂ t):=by
  have hZero:=energy_eq_zero_of_flows hP hcP hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  have hwp:=(uniform_rate_bound_of_flows hP hcP hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc).1
  intro t ht
  have h₁1:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T:=(Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  exact density_eq_of_energy_zero h₁1 h₁T h₂1 h₂T (hwp.memLp t ht) (hZero t ht)

end EulerLean.Euler.PrescribedPatchUniqueness
