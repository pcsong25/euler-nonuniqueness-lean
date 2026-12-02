import EulerLean.Vortex.ReceiverActualUniversalEntrance

/-!
# An auxiliary receiver entrance for any fixed positive phase margin

Printed19--20,38,59,69. For any fixed m>0 the common leading envelope
selects an entrance BEFORE all outgoing orbits. The actual forcing error
then only changes the later small-r threshold. Every phase is controlled;
the positive interval conclusion requires its honest m<=H(psi)<=1.
No shooting interval, variable-weight Euler law or crossing is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ReceiverPositiveMarginEntrance
open Set Filter MeasureTheory SignedCoefficient ReceiverCoefficient Intrinsic
open scoped Topology

/-- The common envelope fixes one entrance for ALL phases at any positive tolerance. -/
theorem exists_leading_entrance {m:ℝ} (hm:0<m):
    ∃sEnt>0,∀ψ s:ℝ,sEnt≤s →
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*leadingForcing ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)-H ψ|≤m/32:=by
  have ht:Tendsto (fun s:ℝ=>s*Real.exp (-lambda*s)) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
  have he:Tendsto (fun s:ℝ=>Real.exp (-lambda*s)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
  have hMajor:Tendsto (fun s:ℝ=>Real.exp (-lambda*s)*(12*s+2*Real.sqrt 2+2))
      atTop (𝓝 0):=by
    have hh:=(ht.const_mul 12).add (he.const_mul (2*Real.sqrt 2+2))
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [] with s
    ring
  obtain ⟨S,hS⟩:=eventually_atTop.mp
    (hMajor.eventually (gt_mem_nhds (by positivity:(0:ℝ)<m/32)))
  refine ⟨max 1 S,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro ψ s hs
  have hs0:0≤s:=(by norm_num:(0:ℝ)≤1).trans ((le_max_left _ _).trans hs)
  have hTail:|weightedPrimitive ψ s|≤m/32:=
    (norm_weightedPrimitive_le ψ s hs0).trans (hS s ((le_max_right _ _).trans hs)).le
  have hc:Continuous (fun t:ℝ=>Real.exp (-lambda*t)*leadingForcing ψ t):=by
    unfold leadingForcing
    fun_prop
  refine ⟨hc.intervalIntegrable 0 s,?_⟩
  simpa only [ReceiverLeadingEntrance.finite_integral,add_sub_cancel_left] using hTail

/-- The leading and actual entrances are the SAME and precede all orbit data.
Only the positive small-scale threshold depends on the later actual orbit. -/
theorem exists_actual_entrance {m:ℝ} (hm:0<m):
    ∃sEnt>0,
    (∀ψ s:ℝ,sEnt≤s →
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*leadingForcing ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)-H ψ|≤m/32) ∧
    ∀(u:ℝ → VortexState) (a K:ℝ),a<0 → 16≤K →
    (∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t) →
    (∀t∈Ioi a,u t∈collisionFree) →
    A (u 0).1 (u 0).2=1 → ActualSaddle.V (u 0).1 (u 0).2=0 →
    0<ActualSaddle.U (u 0).1 (u 0).2 → 0<C (u 0).1 (u 0).2 →
    R (u 0).1 (u 0).2=8*K^2 → OutgoingAsymptotics.outDirection u=1 →
    ∃r₀>0,∀ψ r:ℝ,0<r → r≤r₀ → ∀s:ℝ,sEnt≤s →
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*actualForcing u r ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-H ψ|≤m/16 ∧
      (m≤H ψ → H ψ≤1 →
        15*m/16≤(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t) ∧
        (∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)≤1+m/16):=by
  obtain ⟨sEnt,hEnt,hLeading⟩:=exists_leading_entrance hm
  refine ⟨sEnt,hEnt,hLeading,?_⟩
  intro u a K ha hK hu hfree hA hV hU hC hR hdir
  let E:=36*(4*‖OutgoingAsymptotics.midpointLimit u‖+4224/K)
  have hK0:0<K:=by linarith
  have hE:0<E:=by dsimp only [E];positivity
  let r₀:=lambda*m/(32*E)
  refine ⟨r₀,div_pos (mul_pos lambda_pos hm) (mul_pos (by norm_num) hE),?_⟩
  intro ψ r hr hrr s hs
  have hs0:0≤s:=hEnt.le.trans hs
  have hPoint:=actual_forcing_error ha hK hu hfree hA hV hU hC hR hdir ψ r hr
  have hData:=ReceiverActualUniversalEntrance.finite_weighted_perturbation
    (A:=E*r) (continuousOn_actualForcing ha hr hu ψ)
    (fun t ht=>(hPoint t ht).trans_eq (by dsimp only [E];ring)) hs0
  have hSmall:E*r/lambda≤m/32:=by
    have hh:r*(32*E)≤lambda*m:=(le_div_iff₀ (by positivity:0<32*E)).mp hrr
    apply (div_le_iff₀ lambda_pos).mpr
    nlinarith only [hh]
  have hLead:=hLeading ψ s hs
  have hError:|(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-H ψ|≤m/16:=by
    have hh:=abs_add_le
      ((∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-
        (∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t))
      ((∫t in 0..s,Real.exp (-lambda*t)*leadingForcing ψ t)-H ψ)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh,hData.2.2.2.trans hSmall,hLead.2]
  refine ⟨hData.1,hError,?_⟩
  intro hLower hUpper
  constructor
  · linarith only [hLower,(abs_le.mp hError).1]
  · linarith only [hUpper,(abs_le.mp hError).2]

end EulerLean.Vortex.ReceiverPositiveMarginEntrance
