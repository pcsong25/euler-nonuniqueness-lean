import EulerLean.Vortex.SourceArcCenteredReference

/-!
# Actual norm intervals for the same fixed rotated outgoing reference

PDF15,41--42. The retained isolated orbit's genuine time estimates and
original central labels give BOTH pair lengths and midpoint separation.
ONE fixed rotation preserves their norms. No direction normalization,
fresh orbit/phase, incoming comparison bound or PDE law is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingReferenceNorms
open Set ConfigurationField GeneralPairs

theorem bounds {u:ℝ→VortexState} {a K:ℝ} (ha:a<0) (hK:16≤K)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree:∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (qrot:Circle):
    ∀s∈Ici (0:ℝ),
      let z:=SourceArcCenteredReference.reference qrot u s
      (1≤‖d₁ z‖ ∧ ‖d₁ z‖≤3/2) ∧ (1≤‖d₂ z‖ ∧ ‖d₂ z‖≤3/2) ∧
      (K+s)/2≤‖q z‖ ∧ ‖q z‖≤6*(K+s):=by
  intro s hs
  dsimp only
  have ht:s∈Ioi a:=ha.trans_le hs
  have hp:=proposition22_central_pairs (hu s ht) (hfree s ht)
  have he:=OutgoingAsymptotics.time_estimates ha hK hu hfree hA hV hU hC hR s hs
  have hKs16:16≤K+s:=hK.trans (le_add_of_nonneg_right hs)
  have hSquare:(256:ℝ)≤(K+s)^2:=by
    simpa only [show (16:ℝ)^2=256 by norm_num] using
      pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) hKs16 2
  have hFrac:4/(K+s)^2≤(1/64:ℝ):=by
    calc _≤4/(256:ℝ):=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSquare
         _=1/64:=by norm_num
  have hvlo:1≤‖OutgoingAsymptotics.vector u s‖:=
    (sq_le_sq₀ (by norm_num:(0:ℝ)≤1) (norm_nonneg _)).mp
      (by simpa only [one_pow] using he.2.2.2.2.1)
  have hvhi:‖OutgoingAsymptotics.vector u s‖≤(3/2:ℝ):=by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num:(0:ℝ)≤3/2)).mp
    exact he.2.2.2.2.2.1.trans ((add_le_add le_rfl hFrac).trans (by norm_num))
  have hD₁:d₁ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (OutgoingAsymptotics.vector u s):=by
    change rotation qrot _-rotation qrot _=_
    rw [←map_sub]
    exact congrArg (rotation qrot) hp.2.2.1
  have hD₂:d₂ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (-OutgoingAsymptotics.vector u s):=by
    change rotation qrot _-rotation qrot _=_
    rw [←map_sub]
    exact congrArg (rotation qrot) hp.2.2.2.1
  have hM₁:m₁ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (OutgoingAsymptotics.midpoint u s):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.1
  have hM₂:m₂ (SourceArcCenteredReference.reference qrot u s)=
      rotation qrot (-OutgoingAsymptotics.midpoint u s):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.2
  have hQ:‖q (SourceArcCenteredReference.reference qrot u s)‖=
      2*‖OutgoingAsymptotics.midpoint u s‖:=by
    rw [q,hM₁,hM₂,←map_sub,sub_neg_eq_add,←two_smul ℝ,
      LinearIsometryEquiv.norm_map,norm_smul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤2)]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hD₁,LinearIsometryEquiv.norm_map] using And.intro hvlo hvhi
  · simpa only [hD₂,LinearIsometryEquiv.norm_map,norm_neg] using And.intro hvlo hvhi
  · rw [hQ]
    calc (K+s)/2=2*((K+s)/4):=by ring
         _≤2*‖OutgoingAsymptotics.midpoint u s‖:=mul_le_mul_of_nonneg_left he.2.2.1 (by norm_num)
  · rw [hQ]
    calc _≤2*(3*(K+s)):=mul_le_mul_of_nonneg_left he.2.2.2.1 (by norm_num)
         _=6*(K+s):=by ring

end EulerLean.Vortex.SourceOutgoingReferenceNorms
