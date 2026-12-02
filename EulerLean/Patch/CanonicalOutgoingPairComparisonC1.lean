import EulerLean.Patch.CanonicalNormalizedPairVectorPerturbationC1
import EulerLean.Patch.CanonicalNormalizedPairMidpointPerturbationC1
import EulerLean.Vortex.SourceOutgoingPairGeometry
import EulerLean.Vortex.SourceArcCenteredReference
import EulerLean.Vortex.NeighborComparison

/-!
# One-query comparison with the SAME genuine outgoing reference

Source PDF41--42, the two rows of (5.6). Actual original canonical
transport and initial probabilities produce all physical/normalized
first and variance integrals BEFORE the literal variance identities.
The same retained positive isolated branch and ONE fixed Circle give
true full point-field jets; no patch unforced equation is assigned.

Weak current pair geometry gives entire companion receiver regions and
self separation. Existing normalized actual vector/midpoint estimates
then combine with genuine lower point-field sensitivities. Only actual
pair midpoints subtract the exterior reference; raw normalized density
and the original elapsed clock are unchanged. Vector and midpoint
errors are SUMS of the two pair discrepancies, before any max or AC
norm argument. The arbitrary query caps A,H and all normalized variances
remain literal quantities; their nonnegativity is derived internally.

This proves four derivative-difference bounds at one interior query.
Initial matching, stopped geometry closure, integrated growth and full
outgoing/nonexit conclusions are separate obligations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalOutgoingPairComparisonC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem reference_data {K a s:ℝ} (hK:16≤K) (ha:a<0) (hs:0≤s)
    (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (qrot:Circle):
    let z:=SourceArcCenteredReference.reference qrot u
    HasDerivAt z (field (z s)) s ∧
      (1≤‖GeneralPairs.d₁ (z s)‖ ∧ ‖GeneralPairs.d₁ (z s)‖≤2) ∧
      (1≤‖GeneralPairs.d₂ (z s)‖ ∧ ‖GeneralPairs.d₂ (z s)‖≤2) ∧
      (K+s)/2≤‖GeneralPairs.q (z s)‖ ∧
      ‖GeneralPairs.m₁ (z s)‖≤3*(K+s) ∧ ‖GeneralPairs.m₂ (z s)‖≤3*(K+s):=by
  dsimp only
  have ht:s∈Ioi a:=ha.trans_le hs
  have hp:=proposition22_central_pairs (hu s ht).2 (hu s ht).1
  have he:=OutgoingAsymptotics.time_estimates ha hK (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA hV hU hC hR s hs
  have hKs16:16≤K+s:=hK.trans (le_add_of_nonneg_right hs)
  have hKs:0<K+s:=(by norm_num:0<(16:ℝ)).trans_le hKs16
  have hvlo:1≤‖OutgoingAsymptotics.vector u s‖:=
    (sq_le_sq₀ (by norm_num:0≤(1:ℝ)) (norm_nonneg _)).mp (by simpa only [one_pow] using he.2.2.2.2.1)
  have hvhi:‖OutgoingAsymptotics.vector u s‖≤2:=by
    have htwo:2≤K+s:=(by norm_num: (2:ℝ)≤16).trans hKs16
    have hsquare:4≤(K+s)^2:=by
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) htwo 2
    have hfrac:4/(K+s)^2≤1:=(div_le_one (sq_pos_of_pos hKs)).mpr hsquare
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num:0≤(2:ℝ))).mp
    exact he.2.2.2.2.2.1.trans ((add_le_add le_rfl hfrac).trans (by norm_num))
  have hD₁:GeneralPairs.d₁ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (OutgoingAsymptotics.vector u s):=by
    change rotation qrot _-rotation qrot _=_
    rw [←map_sub]
    exact congrArg (rotation qrot) hp.2.2.1
  have hD₂:GeneralPairs.d₂ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (-OutgoingAsymptotics.vector u s):=by
    change rotation qrot _-rotation qrot _=_
    rw [←map_sub]
    exact congrArg (rotation qrot) hp.2.2.2.1
  have hM₁:GeneralPairs.m₁ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (OutgoingAsymptotics.midpoint u s):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.1
  have hM₂:GeneralPairs.m₂ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (-OutgoingAsymptotics.midpoint u s):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.2
  have hQ:‖GeneralPairs.q (SourceArcCenteredReference.reference qrot u s)‖=
      2*‖OutgoingAsymptotics.midpoint u s‖:=by
    rw [GeneralPairs.q,hM₁,hM₂,←map_sub,sub_neg_eq_add,←two_smul ℝ,
      LinearIsometryEquiv.norm_map,norm_smul,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ))]
  refine ⟨RotationNormalization.hasDerivAt_rotateConfiguration qrot hp.2.1,?_,?_,?_,?_,?_⟩
  · simpa only [hD₁,LinearIsometryEquiv.norm_map] using And.intro hvlo hvhi
  · simpa only [hD₂,LinearIsometryEquiv.norm_map,norm_neg] using And.intro hvlo hvhi
  · rw [hQ]
    calc
      (K+s)/2≤‖OutgoingAsymptotics.midpoint u s‖*2:=by
        apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mp
        simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using he.2.2.1
      _=2*‖OutgoingAsymptotics.midpoint u s‖:=mul_comm _ _
  · simpa only [hM₁,LinearIsometryEquiv.norm_map] using he.2.2.2.1
  · simpa only [hM₂,LinearIsometryEquiv.norm_map,norm_neg] using he.2.2.2.1

private theorem q_difference (y z:Configuration) (c:Plane):
    GeneralPairs.q y-GeneralPairs.q z=
      (GeneralPairs.m₁ y-c-GeneralPairs.m₁ z)-(GeneralPairs.m₂ y-c-GeneralPairs.m₂ z):=by
  unfold GeneralPairs.q
  symm
  rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]

private theorem scaled_power (A B D x:ℝ) (n:ℕ):
    A*x/(D/B)^n=(A*B^n/D^n)*x:=by
  rw [div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

private theorem point_comparison {y z:Configuration} {D ap:ℝ} (c:Plane)
    (hD:4≤D) (hQ:D≤‖GeneralPairs.q y‖) (hQ':D≤‖GeneralPairs.q z‖)
    (ha:0<ap) (hy₁:ap≤‖GeneralPairs.d₁ y‖) (hy₂:ap≤‖GeneralPairs.d₂ y‖)
    (hz₁:ap≤‖GeneralPairs.d₁ z‖) (hz₂:ap≤‖GeneralPairs.d₂ z‖)
    (hY₁:‖GeneralPairs.d₁ y‖≤2) (hY₂:‖GeneralPairs.d₂ y‖≤2)
    (hZ₁:‖GeneralPairs.d₁ z‖≤2) (hZ₂:‖GeneralPairs.d₂ z‖≤2):
    let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
    let Em:=‖GeneralPairs.m₁ y-c-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-c-GeneralPairs.m₂ z‖
    ‖GeneralPairs.vectorRate (GeneralPairs.q y) (GeneralPairs.d₁ y) (GeneralPairs.d₂ y)-
      GeneralPairs.vectorRate (GeneralPairs.q z) (GeneralPairs.d₁ z) (GeneralPairs.d₂ z)‖≤
      (192/D^3)*Ev+(768/D^4)*Em ∧
    ‖GeneralPairs.vectorRate (-GeneralPairs.q y) (GeneralPairs.d₂ y) (GeneralPairs.d₁ y)-
      GeneralPairs.vectorRate (-GeneralPairs.q z) (GeneralPairs.d₂ z) (GeneralPairs.d₁ z)‖≤
      (192/D^3)*Ev+(768/D^4)*Em ∧
    ‖(-kernel (GeneralPairs.d₁ y)+GeneralPairs.midpointCorrection (GeneralPairs.q y) (GeneralPairs.d₁ y) (GeneralPairs.d₂ y))-
      (-kernel (GeneralPairs.d₁ z)+GeneralPairs.midpointCorrection (GeneralPairs.q z) (GeneralPairs.d₁ z) (GeneralPairs.d₂ z))‖≤
      (1/ap^2+20/D^2)*Ev+(64/D^3)*Em ∧
    ‖(-kernel (GeneralPairs.d₂ y)+GeneralPairs.midpointCorrection (-GeneralPairs.q y) (GeneralPairs.d₂ y) (GeneralPairs.d₁ y))-
      (-kernel (GeneralPairs.d₂ z)+GeneralPairs.midpointCorrection (-GeneralPairs.q z) (GeneralPairs.d₂ z) (GeneralPairs.d₁ z))‖≤
      (1/ap^2+20/D^2)*Ev+(64/D^3)*Em:=by
  dsimp only
  have hr:1≤D/2:=(le_div_iff₀ (by norm_num:0<(2:ℝ))).mpr ((by norm_num:(1:ℝ)*2≤4).trans hD)
  have hd:0<D:=(by norm_num:0<(4:ℝ)).trans_le hD
  have hsep:=NeighborBootstrap.pair_arguments hD hQ hY₁ hY₂
  have hsep':=NeighborBootstrap.pair_arguments hD hQ' hZ₁ hZ₂
  have hsepn:=NeighborBootstrap.pair_arguments (Q := -GeneralPairs.q y) hD (by simpa only [norm_neg] using hQ) hY₂ hY₁
  have hsepn':=NeighborBootstrap.pair_arguments (Q := -GeneralPairs.q z) hD (by simpa only [norm_neg] using hQ') hZ₂ hZ₁
  have hq:‖GeneralPairs.q y-GeneralPairs.q z‖≤
      ‖GeneralPairs.m₁ y-c-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-c-GeneralPairs.m₂ z‖:=by
    rw [q_difference y z c];exact norm_sub_le _ _
  have hv₁:=NeighborComparison.vectorRate_comparison hr hY₁ hY₂ hZ₁ hZ₂ hsep hsep'
  have hv₂:=NeighborComparison.vectorRate_comparison hr hY₂ hY₁ hZ₂ hZ₁ hsepn hsepn'
  have hm₁:=NeighborComparison.midpointCorrection_comparison hr hZ₁ hZ₂ hsep hsep'
  have hm₂:=NeighborComparison.midpointCorrection_comparison hr hZ₂ hZ₁ hsepn hsepn'
  have hn:‖-GeneralPairs.q y- -GeneralPairs.q z‖=‖GeneralPairs.q y-GeneralPairs.q z‖:=by
    rw [neg_sub_neg,norm_sub_rev]
  rw [hn] at hv₂ hm₂
  have scale3 (x:ℝ):24*x/(D/2)^3=(192/D^3)*x:=by
    simpa only [show (2:ℝ)^3=8 by norm_num,show (24:ℝ)*8=192 by norm_num] using scaled_power 24 2 D x 3
  have scale4 (x:ℝ):48*x/(D/2)^4=(768/D^4)*x:=by
    simpa only [show (2:ℝ)^4=16 by norm_num,show (48:ℝ)*16=768 by norm_num] using scaled_power 48 2 D x 4
  have scale2 (x:ℝ):5*x/(D/2)^2=(20/D^2)*x:=by
    simpa only [show (2:ℝ)^2=4 by norm_num,show (5:ℝ)*4=20 by norm_num] using scaled_power 5 2 D x 2
  have scaleM (x:ℝ):8*x/(D/2)^3=(64/D^3)*x:=by
    simpa only [show (2:ℝ)^3=8 by norm_num,show (8:ℝ)*8=64 by norm_num] using scaled_power 8 2 D x 3
  simp only [scale3,scale4] at hv₁ hv₂
  simp only [scale2,scaleM] at hm₁ hm₂
  have hV₁:=hv₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity:0≤768/D^4)))
  have hV₂:=hv₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity:0≤768/D^4)))
  have hM₁:=hm₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity:0≤64/D^3)))
  have hM₂:=hm₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity:0≤64/D^3)))
  have hK₁:=norm_kernel_sub_le ha hy₁ hz₁
  have hK₂:=norm_kernel_sub_le ha hy₂ hz₂
  have hEv₁:‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖≤‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖:=le_add_of_nonneg_right (norm_nonneg _)
  have hEv₂:‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖≤‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖:=le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨hV₁,by simpa only [add_comm] using hV₂,?_,?_⟩
  · calc
      _≤‖kernel (GeneralPairs.d₁ y)-kernel (GeneralPairs.d₁ z)‖+
          ‖GeneralPairs.midpointCorrection (GeneralPairs.q y) (GeneralPairs.d₁ y) (GeneralPairs.d₂ y)-
            GeneralPairs.midpointCorrection (GeneralPairs.q z) (GeneralPairs.d₁ z) (GeneralPairs.d₂ z)‖:=by
        rw [add_sub_add_comm]
        simpa only [neg_sub_neg,norm_sub_rev] using norm_add_le (-kernel (GeneralPairs.d₁ y)- -kernel (GeneralPairs.d₁ z)) _
      _≤(1/ap^2)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)+
          ((20/D^2)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)+
          (64/D^3)*(‖GeneralPairs.m₁ y-c-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-c-GeneralPairs.m₂ z‖)):=by
        exact add_le_add (hK₁.trans (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using div_le_div_of_nonneg_right hEv₁ (sq_nonneg ap))) hM₁
      _=_:=by rw [add_mul];ac_rfl
  · calc
      _≤‖kernel (GeneralPairs.d₂ y)-kernel (GeneralPairs.d₂ z)‖+
          ‖GeneralPairs.midpointCorrection (-GeneralPairs.q y) (GeneralPairs.d₂ y) (GeneralPairs.d₁ y)-
            GeneralPairs.midpointCorrection (-GeneralPairs.q z) (GeneralPairs.d₂ z) (GeneralPairs.d₁ z)‖:=by
        rw [add_sub_add_comm]
        simpa only [neg_sub_neg,norm_sub_rev] using norm_add_le (-kernel (GeneralPairs.d₂ y)- -kernel (GeneralPairs.d₂ z)) _
      _≤(1/ap^2)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)+
          ((20/D^2)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)+
          (64/D^3)*(‖GeneralPairs.m₁ y-c-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-c-GeneralPairs.m₂ z‖)):=by
        exact add_le_add (hK₂.trans (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using div_le_div_of_nonneg_right hEv₂ (sq_nonneg ap))) (by simpa only [add_comm] using hM₂)
      _=_:=by rw [add_mul];ac_rfl

private theorem vector_cost {D r L₁ L₂ vo vs F G:ℝ} (hD:0<D)
    (hr:r≤1/4) (hL₁:L₁≤2) (hL₂:L₂≤2) (hvo:0≤vo) (hvs:0≤vs)
    (hF:0≤F) (hG:0≤G):
    (6/(D/4)^4)*L₂*vo+((88/(D/4)^4)*vs)*(L₁+2*r)+F*L₁+G*vo≤
      (67584/D^4)*(vo+vs)+2*F+G*(vo+vs):=by
  have hThree:L₁+2*r≤3:=by
    have hHalf:r≤1/2:=hr.trans (by norm_num)
    have hTwo:2*r≤1:=by simpa only [mul_comm] using (le_div_iff₀ (by norm_num:0<(2:ℝ))).mp hHalf
    simpa only [show (2:ℝ)+1=3 by norm_num] using add_le_add hL₁ hTwo
  have hCoeff:(6/(D/4)^4)*2≤264/(D/4)^4:=by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num:(6:ℝ)*2≤264) (pow_nonneg (by positivity) 4)
  have h88:((88/(D/4)^4)*vs)*3=(264/(D/4)^4)*vs:=by
    calc
      _=((88:ℝ)*3/(D/4)^4)*vs:=by simp only [div_eq_mul_inv];ac_rfl
      _=_:=by norm_num
  calc
    _≤(6/(D/4)^4)*2*vo+((88/(D/4)^4)*vs)*3+F*2+G*vo:=by gcongr
    _=(6/(D/4)^4)*2*vo+(264/(D/4)^4)*vs+2*F+G*vo:=by rw [h88,mul_comm F 2]
    _≤(264/(D/4)^4)*vo+(264/(D/4)^4)*vs+2*F+G*(vo+vs):=by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCoeff hvo) le_rfl) le_rfl)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hvs) hG)
    _=(264/(D/4)^4)*(vo+vs)+2*F+G*(vo+vs):=by simp only [mul_add]
    _=_:=by
      have he:264/(D/4)^4=67584/D^4:=by rw [div_pow,div_div_eq_mul_div];norm_num
      rw [he]

private theorem midpoint_cost {K s ap Em m L vs vo F G:ℝ}
    (hKs:1≤K+s) (_hEm:0≤Em) (hm:m≤3*(K+s)+Em) (hL:L≤2)
    (_hvo:0≤vo) (hvs:0≤vs) (hF:0≤F) (hG:0≤G):
    (1024/ap^3)*(vo+vs)+(G/2)*vo+F*(m+L/2)≤
      (1024/ap^3+G/2)*(vo+vs)+F*(4*(K+s)+Em):=by
  have hML:m+L/2≤4*(K+s)+Em:=by
    have hHalf:L/2≤1:=(div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr (by simpa only [one_mul] using hL)
    calc
      m+L/2≤3*(K+s)+Em+1:=add_le_add hm hHalf
      _≤3*(K+s)+Em+(K+s):=add_le_add le_rfl hKs
      _=4*(K+s)+Em:=by rw [show (4:ℝ)=3+1 by norm_num,add_mul,one_mul];ac_rfl
  calc
    _≤(1024/ap^3)*(vo+vs)+(G/2)*(vo+vs)+F*(4*(K+s)+Em):=by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hvs) (by positivity)))
        (mul_le_mul_of_nonneg_left hML hF)
    _=_:=by rw [add_mul]

private theorem sum_rows (a b c d:ℝ):(c+d)+(a+b)=a+b+c+d:=
  (add_comm _ _).trans (add_assoc _ _ _).symm

/-- Actual forced pair jets compared to the SAME retained outgoing branch. -/
theorem at_time {T d Γ τ S tin:ℝ} (hT:0<T) (hd:0<d) (hΓ:0<Γ)
    (hτ:τ=d^2/Γ) (hS:0≤S) (htin:0≤tin) (hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {K a:ℝ} (hK:16≤K) (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    {s r ap D A H:ℝ} (hs:s∈Ioo (0:ℝ) S) (hr:0<r) (hap:0<ap) (hapmax:ap≤1/2)
    (hrsmall:r≤ap/8) (hD:4≤D) (hDref:D≤(K+s)/2)
    (hPair:let ν:=SourceNormalizationExteriorC1.components tin τ d μ
      let y:=fun v i=>TransportMoment.centroid (ν i) v
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ D≤‖GeneralPairs.q (y s)‖)
    (hCarrier:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r)→μ i (time tin τ s) x=0)
    {W:Set Plane} (hW:Convex ℝ W)
    (hObs:∀i:Fin 4,Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r))⊆W)
    (hRefMem:CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin (time tin τ s)∈W)
    (hC:∀x∈W,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (hA:∀x∈W,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A)
    (hH:∀x∈W,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H):
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun v i=>TransportMoment.centroid (ν i) v
    let z:=SourceArcCenteredReference.reference qrot u
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let δd₁:=fun v=>GeneralPairs.d₁ (y v)-GeneralPairs.d₁ (z v)
    let δd₂:=fun v=>GeneralPairs.d₂ (y v)-GeneralPairs.d₂ (z v)
    let δm₁:=fun v=>GeneralPairs.m₁ (y v)-d⁻¹ • c (time tin τ v)-GeneralPairs.m₁ (z v)
    let δm₂:=fun v=>GeneralPairs.m₂ (y v)-d⁻¹ • c (time tin τ v)-GeneralPairs.m₂ (z v)
    let Ev:=‖δd₁ s‖+‖δd₂ s‖
    let Em:=‖δm₁ s‖+‖δm₂ s‖
    let v:=fun i=>CorrectedEnergyStatic.variance (ν i s)
    let Vsum:=∑i,v i
    let BV:=(192/D^3)*Ev+(768/D^4)*Em+(67584/D^4)*Vsum+2*(τ*A)+(τ*d*H)*Vsum
    let BM:=(1/ap^2+20/D^2)*Ev+(64/D^3)*Em+(1024/ap^3+τ*d*H/2)*Vsum+(τ*A)*(4*(K+s)+Em)
    (∀i,Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      Integrable (fun x:Plane=>μ i (time tin τ s) x*‖x-TransportMoment.centroid (μ i) (time tin τ s)‖^2) volume ∧
      Integrable (fun x:Plane=>ν i s x*‖x-y s i‖^2) volume ∧
      v i=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ i (time tin τ s)) ∧ 0≤v i) ∧
    HasDerivAt δd₁ (deriv δd₁ s) s ∧ HasDerivAt δd₂ (deriv δd₂ s) s ∧
    HasDerivAt δm₁ (deriv δm₁ s) s ∧ HasDerivAt δm₂ (deriv δm₂ s) s ∧
    ‖deriv δd₁ s‖≤BV ∧ ‖deriv δd₂ s‖≤BV ∧ ‖deriv δm₁ s‖≤BM ∧ ‖deriv δm₂ s‖≤BM:=by
  dsimp only
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun v i=>TransportMoment.centroid (ν i) v
  let z:=SourceArcCenteredReference.reference qrot u
  let b:=fun v i=>TransportMoment.centroid (μ i) v
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let m₁:=fun v=>GeneralPairs.m₁ (y v)-d⁻¹ • c (time tin τ v)
  let m₂:=fun v=>GeneralPairs.m₂ (y v)-d⁻¹ • c (time tin τ v)
  let δd₁:=fun v=>GeneralPairs.d₁ (y v)-GeneralPairs.d₁ (z v)
  let δd₂:=fun v=>GeneralPairs.d₂ (y v)-GeneralPairs.d₂ (z v)
  let δm₁:=fun v=>m₁ v-GeneralPairs.m₁ (z v)
  let δm₂:=fun v=>m₂ v-GeneralPairs.m₂ (z v)
  let Ev:=‖δd₁ s‖+‖δd₂ s‖
  let Em:=‖δm₁ s‖+‖δm₂ s‖
  let v:=fun i=>CorrectedEnergyStatic.variance (ν i s)
  have htau:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have ht:t∈Ioo (0:ℝ) T:=by
    have hl:=mul_pos htau hs.1
    have hu':=mul_lt_mul_of_pos_left hs.2 htau
    constructor <;> dsimp only [t,time] <;> linarith only [hl,hu',htin,hEnd]
  have hn:=CanonicalNormalizedPairDynamicsC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ
  have hCenter (i:Fin 4):b t i=d • y s i:=by
    rw [show y s i=d⁻¹ • b t i from (hn.1 s (Ioo_subset_Icc_self hs) i).2.2,
      smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hrmax:r≤1/4:=by linarith only [hrsmall,hapmax]
  have hR:=SourceOutgoingPairGeometry.scaled_regions (y s) hd hD hPair.2.2 hPair.1.2 hPair.2.1.2 hr.le hrmax
  have hObs₁ (i:Fin 4) (hi:i=0∨i=2):
      Metric.closedBall (b t i) (2*(d*r))⊆Metric.closedBall (d • GeneralPairs.m₁ (y s)) (d*(‖GeneralPairs.d₁ (y s)‖/2+2*r)):=by
    rw [hCenter];exact hR.2.2.1 i hi
  have hObs₂ (i:Fin 4) (hi:i=1∨i=3):
      Metric.closedBall (b t i) (2*(d*r))⊆Metric.closedBall (d • GeneralPairs.m₂ (y s)) (d*(‖GeneralPairs.d₂ (y s)‖/2+2*r)):=by
    rw [hCenter];exact hR.2.2.2.1 i hi
  have hGap₁ (x:Plane) (hx:x∈Metric.closedBall (d • GeneralPairs.m₁ (y s)) (d*(‖GeneralPairs.d₁ (y s)‖/2+2*r))):
      d*(D/4)≤‖x-b t 1‖ ∧ d*(D/4)≤‖x-b t 3‖:=by
    rw [hCenter 1,hCenter 3];exact hR.2.2.2.2.1 x hx
  have hGap₂ (x:Plane) (hx:x∈Metric.closedBall (d • GeneralPairs.m₂ (y s)) (d*(‖GeneralPairs.d₂ (y s)‖/2+2*r))):
      d*(D/4)≤‖x-b t 0‖ ∧ d*(D/4)≤‖x-b t 2‖:=by
    rw [hCenter 0,hCenter 2];exact hR.2.2.2.2.2.1 x hx
  have hDpos:0<D:=by linarith only [hD]
  have hFar:4*r≤D/4:=by linarith only [hrsmall,hapmax,hD]
  have hVR:=CanonicalNormalizedPairVectorPerturbationC1.bound_at hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass hs hr (by positivity:D/4>0) hFar
    hCarrier hR.1 hR.2.1 hObs₁ hGap₁ hObs₂ hGap₂ hW hObs hC hA hH
  have hSep:=SourceOutgoingPairGeometry.self_separation (y s) hD hPair.2.2 hPair.1.2 hPair.2.1.2
    hap hapmax hPair.1.1 hPair.2.1.1
  have hSepP (i j:Fin 4) (hji:j≠i):d*ap≤‖b t i-b t j‖:=by
    rw [hCenter i,hCenter j,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hSep.1 i j hji.symm) hd.le
  have hMR:=CanonicalNormalizedPairMidpointPerturbationC1.bound_at hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass hs hr hap hrsmall hCarrier hSepP
    hW hObs hRefMem hC hA hH
  have hPos (i:Fin 4):∀ᵐx∂(volume:Measure Plane),0≤μ i t x:=
    (IntervalClusterEnergy.transported_patch_properties hT hflow (htr i) (h1 i) (hTop i)
      (hpos i) (hmass i) (Ioo_subset_Icc_self ht)).2.2.1
  have hv (i:Fin 4):0≤v i:=by
    rw [show v i=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ i t) from (hVR.1 i).2.2.2.2]
    apply mul_nonneg (sq_nonneg _)
    exact integral_nonneg_of_ae ((hPos i).mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) t
  have hAN:0≤A:=(norm_nonneg (fderiv ℝ V (c t))).trans (hA _ hRefMem)
  have hHN:0≤H:=(norm_nonneg (fderiv ℝ (fderiv ℝ V) (c t))).trans (hH _ hRefMem)
  have hF:0≤τ*A:=mul_nonneg htau.le hAN
  have hG:0≤τ*d*H:=mul_nonneg (mul_nonneg htau.le hd.le) hHN
  have hRef:=reference_data hK ha hs.1.le u hu hA₀ hV₀ hU₀ hC₀ hR₀ qrot
  have hz₁:=GeneralPairs.hasDerivAt_d₁ hRef.1
  have hz₂:=GeneralPairs.hasDerivAt_d₂ hRef.1
  have hzm₁:=GeneralPairs.hasDerivAt_m₁ hRef.1
  have hzm₂:=GeneralPairs.hasDerivAt_m₂ hRef.1
  have hδd₁:HasDerivAt δd₁ (deriv (fun v=>GeneralPairs.d₁ (y v)) s-
      GeneralPairs.vectorRate (GeneralPairs.q (z s)) (GeneralPairs.d₁ (z s)) (GeneralPairs.d₂ (z s))) s:=hVR.2.1.sub hz₁
  have hδd₂:HasDerivAt δd₂ (deriv (fun v=>GeneralPairs.d₂ (y v)) s-
      GeneralPairs.vectorRate (-GeneralPairs.q (z s)) (GeneralPairs.d₂ (z s)) (GeneralPairs.d₁ (z s))) s:=hVR.2.2.1.sub hz₂
  have hδm₁:HasDerivAt δm₁ (deriv m₁ s-
      (-kernel (GeneralPairs.d₁ (z s))+GeneralPairs.midpointCorrection (GeneralPairs.q (z s)) (GeneralPairs.d₁ (z s)) (GeneralPairs.d₂ (z s)))) s:=hMR.2.1.sub hzm₁
  have hδm₂:HasDerivAt δm₂ (deriv m₂ s-
      (-kernel (GeneralPairs.d₂ (z s))+GeneralPairs.midpointCorrection (-GeneralPairs.q (z s)) (GeneralPairs.d₂ (z s)) (GeneralPairs.d₁ (z s)))) s:=hMR.2.2.1.sub hzm₂
  have hPoint:=point_comparison (d⁻¹ • c t) hD hPair.2.2 (hDref.trans hRef.2.2.2.1)
    hap hPair.1.1 hPair.2.1.1 (by linarith only [hapmax,hRef.2.1.1]) (by linarith only [hapmax,hRef.2.2.1.1])
    hPair.1.2 hPair.2.1.2 hRef.2.1.2 hRef.2.2.1.2
  have hv02:0≤v 0+v 2:=add_nonneg (hv 0) (hv 2)
  have hv13:0≤v 1+v 3:=add_nonneg (hv 1) (hv 3)
  have hSum:(v 0+v 2)+(v 1+v 3)=∑i,v i:=by rw [Fin.sum_univ_four];ac_rfl
  have hSum':(v 1+v 3)+(v 0+v 2)=∑i,v i:=by rw [add_comm,hSum]
  have hVB₁:‖deriv (fun v=>GeneralPairs.d₁ (y v)) s-
      GeneralPairs.vectorRate (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))‖≤
      (67584/D^4)*(∑i,v i)+2*(τ*A)+(τ*d*H)*(∑i,v i):=by
    exact hVR.2.2.2.1.trans (by simpa only [hSum] using vector_cost hDpos hrmax hPair.1.2 hPair.2.1.2 hv02 hv13 hF hG)
  have hVB₂:‖deriv (fun v=>GeneralPairs.d₂ (y v)) s-
      GeneralPairs.vectorRate (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))‖≤
      (67584/D^4)*(∑i,v i)+2*(τ*A)+(τ*d*H)*(∑i,v i):=by
    exact hVR.2.2.2.2.trans (by simpa only [hSum'] using vector_cost hDpos hrmax hPair.2.1.2 hPair.1.2 hv13 hv02 hF hG)
  have hEm₁:‖δm₁ s‖≤Em:=le_add_of_nonneg_right (norm_nonneg _)
  have hEm₂:‖δm₂ s‖≤Em:=le_add_of_nonneg_left (norm_nonneg _)
  have hM₁:‖m₁ s‖≤3*(K+s)+Em:=by
    have he:m₁ s=δm₁ s+GeneralPairs.m₁ (z s):=sub_add_cancel _ _ |>.symm
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [hEm₁,hRef.2.2.2.2.1])
  have hM₂:‖m₂ s‖≤3*(K+s)+Em:=by
    have he:m₂ s=δm₂ s+GeneralPairs.m₂ (z s):=sub_add_cancel _ _ |>.symm
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [hEm₂,hRef.2.2.2.2.2])
  have hKs:1≤K+s:=by linarith only [hK,hs.1]
  have hEm:0≤Em:=add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hMB₁:‖deriv m₁ s-(-kernel (GeneralPairs.d₁ (y s))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s)))‖≤
      (1024/ap^3+τ*d*H/2)*(∑i,v i)+(τ*A)*(4*(K+s)+Em):=by
    exact hMR.2.2.2.1.trans (by simpa only [hSum] using midpoint_cost (ap:=ap) hKs hEm hM₁ hPair.1.2 hv02 hv13 hF hG)
  have hMB₂:‖deriv m₂ s-(-kernel (GeneralPairs.d₂ (y s))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s)))‖≤
      (1024/ap^3+τ*d*H/2)*(∑i,v i)+(τ*A)*(4*(K+s)+Em):=by
    exact hMR.2.2.2.2.trans (by simpa only [hSum'] using midpoint_cost (ap:=ap) hKs hEm hM₂ hPair.2.1.2 hv13 hv02 hF hG)
  refine ⟨?_,hδd₁.differentiableAt.hasDerivAt,hδd₂.differentiableAt.hasDerivAt,
    hδm₁.differentiableAt.hasDerivAt,hδm₂.differentiableAt.hasDerivAt,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(hVR.1 i).1,(hVR.1 i).2.1,(hVR.1 i).2.2.1,(hVR.1 i).2.2.2.1,(hVR.1 i).2.2.2.2,hv i⟩
  · rw [hδd₁.deriv]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hVB₁ hPoint.1).trans_eq (by ac_rfl))
  · rw [hδd₂.deriv]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hVB₂ hPoint.2.1).trans_eq (by ac_rfl))
  · rw [hδm₁.deriv]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hMB₁ hPoint.2.2.1).trans_eq (sum_rows
      ((1/ap^2+20/D^2)*Ev) ((64/D^3)*Em) ((1024/ap^3+τ*d*H/2)*(∑i,v i)) ((τ*A)*(4*(K+s)+Em))))
  · rw [hδm₂.deriv]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hMB₂ hPoint.2.2.2).trans_eq (sum_rows
      ((1/ap^2+20/D^2)*Ev) ((64/D^3)*Em) ((1024/ap^3+τ*d*H/2)*(∑i,v i)) ((τ*A)*(4*(K+s)+Em))))

end EulerLean.Patch.CanonicalOutgoingPairComparisonC1
