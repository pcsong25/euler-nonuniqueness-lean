import EulerLean.Vortex.ReceiverLeadingEntrance

/-!
# Actual auxiliary receiver entrance with the leading entrance fixed first

Printed18--20,38,59. Actual forcing continuity and its proved pointwise
error give genuine finite weighted integrability before subtraction.
The universal leading entrance is chosen before ANY outgoing orbit; only
the small-r threshold depends on that later orbit. No Euler discrepancy,
variable-weight comparison, phase retuning or crossing is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ReceiverActualUniversalEntrance
open Set Filter MeasureTheory SignedCoefficient ReceiverCoefficient Intrinsic
open scoped Topology

/-- A pointwise forcing error gives a uniform finite weighted error.
All finite weighted rows are genuinely integrable before subtraction. -/
theorem finite_weighted_perturbation {f:ℝ → ℝ} {A ψ s:ℝ}
    (hf:ContinuousOn f (Ici 0))
    (herr:∀t∈Ici (0:ℝ),|f t-leadingForcing ψ t|≤A) (hs:0≤s):
    IntervalIntegrable (fun t=>Real.exp (-lambda*t)*f t) volume 0 s ∧
    IntervalIntegrable (fun t=>Real.exp (-lambda*t)*(f t-leadingForcing ψ t)) volume 0 s ∧
    |∫t in 0..s,Real.exp (-lambda*t)*(f t-leadingForcing ψ t)|≤A/lambda ∧
    |(∫t in 0..s,Real.exp (-lambda*t)*f t)-
      (∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)|≤A/lambda:=by
  have hA:0≤A:=(abs_nonneg (f 0-leadingForcing ψ 0)).trans (herr 0 (show (0:ℝ)≤0 from le_rfl))
  have he:Continuous (fun t:ℝ=>Real.exp (-lambda*t)):=by fun_prop
  have hl:Continuous (leadingForcing ψ):=by unfold leadingForcing;fun_prop
  have hIf:IntervalIntegrable (fun t=>Real.exp (-lambda*t)*f t) volume 0 s:=
    ContinuousOn.intervalIntegrable_of_Icc hs
      ((he.continuousOn.mul hf).mono (fun _ ht=>ht.1))
  have hIl:IntervalIntegrable (fun t=>Real.exp (-lambda*t)*leadingForcing ψ t) volume 0 s:=
    (he.mul hl).intervalIntegrable 0 s
  have hIe:IntervalIntegrable (fun t=>Real.exp (-lambda*t)*(f t-leadingForcing ψ t)) volume 0 s:=
    ContinuousOn.intervalIntegrable_of_Icc hs
      ((he.continuousOn.mul (hf.sub hl.continuousOn)).mono (fun _ ht=>ht.1))
  have hMajorI:IntegrableOn (fun t:ℝ=>A*Real.exp (-lambda*t)) (Ioi 0):=
    (integrableOn_exp_mul_Ioi (by linarith [lambda_pos]:-lambda<0) 0).const_mul A
  have hMajorFinite:IntervalIntegrable (fun t:ℝ=>A*Real.exp (-lambda*t)) volume 0 s:=
    (he.const_mul A).intervalIntegrable 0 s
  have hSubset:(∫t in Ioc (0:ℝ) s,A*Real.exp (-lambda*t))≤
      ∫t in Ioi (0:ℝ),A*Real.exp (-lambda*t):=
    setIntegral_mono_set hMajorI
      (Eventually.of_forall (fun t=>mul_nonneg hA (Real.exp_pos _).le))
      (Eventually.of_forall (fun _ ht=>ht.1))
  have hMajorTotal:(∫t in Ioi (0:ℝ),A*Real.exp (-lambda*t))=A/lambda:=by
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith [lambda_pos]:-lambda<0) 0]
    simp [div_eq_mul_inv]
  have hError:|∫t in 0..s,Real.exp (-lambda*t)*(f t-leadingForcing ψ t)|≤A/lambda:=by
    change ‖∫t in 0..s,Real.exp (-lambda*t)*(f t-leadingForcing ψ t)‖≤_
    calc
      _≤∫t in 0..s,A*Real.exp (-lambda*t):=by
        apply intervalIntegral.norm_integral_le_of_norm_le hs _ hMajorFinite
        filter_upwards [] with t ht
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (herr t ht.1.le) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      _≤∫t in Ioi (0:ℝ),A*Real.exp (-lambda*t):=by
        rw [intervalIntegral.integral_of_le hs]
        exact hSubset
      _=A/lambda:=hMajorTotal
  refine ⟨hIf,hIe,hError,?_⟩
  rw [←intervalIntegral.integral_sub hIf hIl]
  simpa only [mul_sub] using hError

/-- The SAME leading band and entrance precede all actual outgoing orbits.
Only the small-scale threshold is selected after the actual orbit. -/
theorem exists_universal_entrance:
    ∃δ>0,∃sEnt>0,(∀ψ∈Icc (-δ) δ,1≤H ψ) ∧
    ∀(u:ℝ → VortexState) (a K:ℝ),a<0 → 16≤K →
    (∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t) →
    (∀t∈Ioi a,u t∈collisionFree) →
    A (u 0).1 (u 0).2=1 → ActualSaddle.V (u 0).1 (u 0).2=0 →
    0<ActualSaddle.U (u 0).1 (u 0).2 → 0<C (u 0).1 (u 0).2 →
    R (u 0).1 (u 0).2=8*K^2 → OutgoingAsymptotics.outDirection u=1 →
    ∃r₀>0,∀ψ∈Icc (-δ) δ,∀r:ℝ,0<r → r≤r₀ → ∀s:ℝ,sEnt≤s →
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*actualForcing u r ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-H ψ|≤1/16 ∧
      (15/16:ℝ)≤(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t) ∧
      (∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)≤2*(Real.sqrt 2+1)+1/16:=by
  obtain ⟨δ,hδ,sEnt,hEnt,hBand,hLeading⟩:=ReceiverLeadingEntrance.exists_universal_entrance
  refine ⟨δ,hδ,sEnt,hEnt,hBand,?_⟩
  intro u a K ha hK hu hfree hA hV hU hC hR hdir
  let E:=36*(4*‖OutgoingAsymptotics.midpointLimit u‖+4224/K)
  have hK0:0<K:=by linarith
  have hE:0<E:=by dsimp only [E];positivity
  let r₀:=lambda/(32*E)
  refine ⟨r₀,div_pos lambda_pos (mul_pos (by norm_num) hE),?_⟩
  intro ψ hψ r hr hrr s hs
  have hs0:0≤s:=hEnt.le.trans hs
  have hPoint:=actual_forcing_error ha hK hu hfree hA hV hU hC hR hdir ψ r hr
  have hData:=finite_weighted_perturbation
    (A:=E*r) (continuousOn_actualForcing ha hr hu ψ)
    (fun t ht=>(hPoint t ht).trans_eq (by dsimp only [E];ring)) hs0
  have hSmall:E*r/lambda≤1/32:=by
    have hh:r*(32*E)≤lambda:=(le_div_iff₀ (by positivity:0<32*E)).mp hrr
    apply (div_le_iff₀ lambda_pos).mpr
    nlinarith only [hh]
  have hLead:=hLeading ψ hψ s hs
  have hError:|(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-H ψ|≤1/16:=by
    have hh:=abs_add_le
      ((∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-
        (∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t))
      ((∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)-H ψ)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh,hData.2.2.2.trans hSmall,hLead.2.1]
  refine ⟨hData.1,hError,?_,?_⟩
  · linarith only [hBand ψ hψ,(abs_le.mp hError).1]
  · linarith only [(le_abs_self (H ψ)).trans (ReceiverLeadingEntrance.abs_H_le ψ),
      (abs_le.mp hError).2]

end EulerLean.Vortex.ReceiverActualUniversalEntrance
