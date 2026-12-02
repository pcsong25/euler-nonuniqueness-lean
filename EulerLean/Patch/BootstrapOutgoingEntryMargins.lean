import EulerLean.Patch.BootstrapOutgoingEntryLocalization
import EulerLean.Patch.SourceCanonicalCompanionSharp
import EulerLean.Patch.SourceConvexEntryMidpoint
import EulerLean.Patch.OriginalOrdinaryArcPrefixes
import Batteries.Tactic.OpenPrivate

/-! Robust actual entry projections from the same measured configuration. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingEntryMargins
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs RotationNormalization
open BootstrapFinitePair BootstrapRegimeGeometry Definition41 Scales
open private norm_q from EulerLean.Patch.SourceConvexEntryMidpoint

/-- No relabeling: the literal four-tag midpoint map has norm at most two. -/
theorem q_close (u z : Configuration) : ‖GeneralPairs.q u-GeneralPairs.q z‖≤2*‖u-z‖ := by
  have he : GeneralPairs.q (u-z)=GeneralPairs.q u-GeneralPairs.q z := by
    simp only [GeneralPairs.q,m₁,m₂,Pi.sub_apply]
    ring
  have hh := norm_q (u-z)
  rw [he] at hh
  have hi (i:Fin 4) : ‖(u-z) i‖≤‖u-z‖ := norm_le_pi_norm (u-z) i
  linarith only [hh,hi 0,hi 1,hi 2,hi 3]

theorem d_close (u z : Configuration) (i j : Fin 4) :
    ‖(u i-u j)-(z i-z j)‖≤2*‖u-z‖ := by
  have he : (u i-u j)-(z i-z j)=(u i-z i)-(u j-z j) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by
    have hi:=norm_le_pi_norm (u-z) i
    have hj:=norm_le_pi_norm (u-z) j
    change ‖u i-z i‖≤‖u-z‖ at hi
    change ‖u j-z j‖≤‖u-z‖ at hj
    linarith only [hi,hj])

/-- Kernel continuity is quantitative on the genuine two pair gaps. -/
theorem velocity_close_quarter (u z : Configuration)
    (hu1:(1/4:ℝ)≤‖d₁ u‖) (hu2:(1/4:ℝ)≤‖d₂ u‖)
    (hz1:(1/4:ℝ)≤‖d₁ z‖) (hz2:(1/4:ℝ)≤‖d₂ z‖) :
    ‖(-kernel (d₁ u)+kernel (d₂ u))-(-kernel (d₁ z)+kernel (d₂ z))‖≤64*‖u-z‖ := by
  have hk1:=norm_kernel_sub_le (by norm_num:(0:ℝ)<1/4) hu1 hz1
  have hk2:=norm_kernel_sub_le (by norm_num:(0:ℝ)<1/4) hu2 hz2
  norm_num [div_eq_mul_inv] at hk1 hk2
  have he : (-kernel (d₁ u)+kernel (d₂ u))-(-kernel (d₁ z)+kernel (d₂ z))=
      -(kernel (d₁ u)-kernel (d₁ z))+(kernel (d₂ u)-kernel (d₂ z)) := by abel
  rw [he]
  have hn:=norm_add_le (-(kernel (d₁ u)-kernel (d₁ z))) (kernel (d₂ u)-kernel (d₂ z))
  rw [norm_neg] at hn
  have h1:=d_close u z 0 2
  have h2:=d_close u z 1 3
  change ‖d₁ u-d₁ z‖≤2*‖u-z‖ at h1
  change ‖d₂ u-d₂ z‖≤2*‖u-z‖ at h2
  linarith only [hn,hk1,hk2,h1,h2]

/-- Strict surplus relative to the printed improved cone, before paying
any subsequent dynamical error. -/
theorem surplus_cone {v z e : Plane} {A M ε δ : ℝ} (he:‖e‖=1)
    (hA:0≤A) (hε:0≤ε) (hε1:ε≤1)
    (hP:4*A≤ inner ℝ z e) (hN:‖z‖≤M/4)
    (hT:|inner ℝ z (perp e)|≤(ε/4)*inner ℝ z e)
    (hc:‖v-z‖≤δ) (hδA:δ≤A) (hδM:δ≤M/8) (hδT:δ≤ε*A/16) :
    3*A≤ inner ℝ v e ∧ ‖v‖≤3*M/8 ∧ |inner ℝ v (perp e)|≤(3*ε/8)*inner ℝ v e := by
  have hδ0:0≤δ := (norm_nonneg _).trans hc
  have hp:=abs_real_inner_le_norm (v-z) e
  rw [inner_sub_left,he,mul_one] at hp
  have hp':|inner ℝ v e-inner ℝ z e|≤δ := hp.trans hc
  have hpar:3*A≤ inner ℝ v e := by linarith only [(abs_le.mp hp').1,hP,hδA]
  have hep:‖perp e‖=1 := (NeighborBootstrap.norm_perp e).trans he
  have ht:=abs_real_inner_le_norm (v-z) (perp e)
  rw [inner_sub_left,hep,mul_one] at ht
  have ht':|inner ℝ v (perp e)-inner ℝ z (perp e)|≤δ := ht.trans hc
  have hn:‖v‖≤δ+M/4 := by
    calc
      _=‖(v-z)+z‖ := by rw [sub_add_cancel]
      _≤‖v-z‖+‖z‖ := norm_add_le _ _
      _≤_ := add_le_add hc hN
  refine ⟨hpar,by linarith only [hn,hδM],?_⟩
  have hraw:|inner ℝ v (perp e)|≤(ε/4)*inner ℝ z e+δ := by
    have hh:=abs_add_le (inner ℝ v (perp e)-inner ℝ z (perp e)) (inner ℝ z (perp e))
    rw [sub_add_cancel] at hh
    linarith only [hh,ht',hT]
  have hz:inner ℝ z e≤ inner ℝ v e+δ := by linarith only [(abs_le.mp hp').1]
  have hzε:=mul_le_mul_of_nonneg_left hz (by positivity:0≤ε/4)
  have hErr:(ε/4+1)*δ≤2*δ := by nlinarith only [hε1,hδ0]
  have hsmall:A≤ inner ℝ v e := by linarith only [hpar,hA]
  have hpay:=mul_le_mul_of_nonneg_left hsmall (by positivity:0≤ε/8)
  nlinarith only [hraw,hzε,hErr,hδT,hpay]

/-- Uniform measured-reference geometry under its SAME original rotation. -/
theorem reference_vectors {C:Constants} {r:Reference} (hv:r.valid C) (Q:Circle) :
    let z:=rotateConfiguration Q (r.config r.Ta)
    let e:=((Q*r.baseDirection:Circle):Plane)
    let w:=-kernel (d₁ z)+kernel (d₂ z)
    4*C.c₀*C.Kout≤ inner ℝ (GeneralPairs.q z) e ∧
    ‖GeneralPairs.q z‖≤C.C₀*C.Kout/4 ∧
    |inner ℝ (GeneralPairs.q z) (perp e)|≤(C.ε₀/4)*inner ℝ (GeneralPairs.q z) e ∧
    4*C.c₀≤ inner ℝ w e ∧ ‖w‖≤C.C₀/4 ∧
    |inner ℝ w (perp e)|≤(C.ε₀/4)*inner ℝ w e ∧
    (1/2:ℝ)≤‖d₁ z‖ ∧ (1/2:ℝ)≤‖d₂ z‖ := by
  have hK:0<C.Kout:=hv.1.2.2.2.2.2.2.1
  have hRef:=hv.2.2.2.2.2.2.1
  have hext:=hv.2.1
  have hTa:=hv.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hP,hV,hN,hVN,hT,hVT,_⟩:=hv
  dsimp only at hP hV hN hVN hT hVT ⊢
  have hq:GeneralPairs.q (rotateConfiguration Q (r.config r.Ta))=
      rotation Q (GeneralPairs.q (r.config r.Ta)):=by
    simp only [GeneralPairs.q,m₁,m₂,rotateConfiguration,rotation_apply]
    ring
  have hd1:d₁ (rotateConfiguration Q (r.config r.Ta))=rotation Q (d₁ (r.config r.Ta)):=by
    simp only [d₁,rotateConfiguration,←map_sub]
  have hd2:d₂ (rotateConfiguration Q (r.config r.Ta))=rotation Q (d₂ (r.config r.Ta)):=by
    simp only [d₂,rotateConfiguration,←map_sub]
  have hw:-kernel (d₁ (rotateConfiguration Q (r.config r.Ta)))+
      kernel (d₂ (rotateConfiguration Q (r.config r.Ta)))=
      rotation Q (-kernel (d₁ (r.config r.Ta))+kernel (d₂ (r.config r.Ta))):=by
    rw [hd1,hd2,kernel_rotation,kernel_rotation,map_add,map_neg]
  have he:((Q*r.baseDirection:Circle):Plane)=rotation Q (r.baseDirection:Plane):=rfl
  obtain ⟨θ,hθ,hQ⟩:=BootstrapArcCoordinates.bounded_angle Q
  have h1:=OriginalOrdinaryArcPrefixes.incoming_reference_separation hext hRef θ hTa.le 0 2 (by decide)
  have h2:=OriginalOrdinaryArcPrefixes.incoming_reference_separation hext hRef θ hTa.le 1 3 (by decide)
  rw [hQ] at h1 h2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hq,he,LinearIsometryEquiv.inner_map_map] using hP
  · rw [hq,LinearIsometryEquiv.norm_map]
    exact (div_le_iff₀ hK).mp hN |>.trans_eq (by ring)
  · simpa only [Definition41.cone,hq,he,perp_rotation,LinearIsometryEquiv.inner_map_map] using hT
  · simpa only [hw,he,LinearIsometryEquiv.inner_map_map] using hV
  · simpa only [hw,LinearIsometryEquiv.norm_map] using hVN
  · simpa only [Definition41.cone,hw,he,perp_rotation,LinearIsometryEquiv.inner_map_map] using hVT
  · exact h1
  · exact h2

/-- Arbitrary measured accuracy supplies a surplus for BOTH the true
position and its actual frozen velocity; no separate reference is chosen. -/
theorem configuration_surplus {C:Constants} {r:Reference} (hv:r.valid C)
    (hK:1≤C.Kout) (hε:C.ε₀≤1) :
    ∃ γ>0,∀ (Q:Circle) (u:Configuration),
    ‖u-rotateConfiguration Q (r.config r.Ta)‖<γ →
    let e:=((Q*r.baseDirection:Circle):Plane)
    let w:=-kernel (d₁ u)+kernel (d₂ u)
    (3*C.c₀*C.Kout≤ inner ℝ (GeneralPairs.q u) e ∧
      ‖GeneralPairs.q u‖≤3*C.C₀*C.Kout/8 ∧
      |inner ℝ (GeneralPairs.q u) (perp e)|≤(3*C.ε₀/8)*inner ℝ (GeneralPairs.q u) e) ∧
    (3*C.c₀≤ inner ℝ w e ∧ ‖w‖≤3*C.C₀/8 ∧
      |inner ℝ w (perp e)|≤(3*C.ε₀/8)*inner ℝ w e) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,hC,hε0⟩:=hv.1
  let γ:=min (1/8) (min (C.c₀/128) (min (C.C₀/1024) (C.ε₀*C.c₀/2048)))
  have hγ:0<γ:=lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hγ8:γ≤1/8:=min_le_left _ _
  have hγc:γ≤C.c₀/128:=(min_le_right _ _).trans (min_le_left _ _)
  have hγC:γ≤C.C₀/1024:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγε:γ≤C.ε₀*C.c₀/2048:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨γ,hγ,?_⟩
  intro Q u hu
  let z:=rotateConfiguration Q (r.config r.Ta)
  let e:=((Q*r.baseDirection:Circle):Plane)
  have he:‖e‖=1:=Circle.norm_coe _
  obtain ⟨hP,hN,hT,hV,hVN,hVT,hz1,hz2⟩:=reference_vectors hv Q
  have hq:= (q_close u z).trans (mul_le_mul_of_nonneg_left hu.le (by norm_num))
  have h1:=d_close u z 0 2
  have h2:=d_close u z 1 3
  change ‖d₁ u-d₁ z‖≤2*‖u-z‖ at h1
  change ‖d₂ u-d₂ z‖≤2*‖u-z‖ at h2
  have hu1:(1/4:ℝ)≤‖d₁ u‖:=by
    linarith only [norm_sub_norm_le (d₁ z) (d₁ u),norm_sub_rev (d₁ z) (d₁ u),h1,hz1,hu.le,hγ8]
  have hu2:(1/4:ℝ)≤‖d₂ u‖:=by
    linarith only [norm_sub_norm_le (d₂ z) (d₂ u),norm_sub_rev (d₂ z) (d₂ u),h2,hz2,hu.le,hγ8]
  have hw:‖(-kernel (d₁ u)+kernel (d₂ u))-(-kernel (d₁ z)+kernel (d₂ z))‖≤64*γ:=
    (velocity_close_quarter u z hu1 hu2 (by linarith only [hz1]) (by linarith only [hz2])).trans
      (mul_le_mul_of_nonneg_left hu.le (by norm_num))
  have hck:C.c₀≤C.c₀*C.Kout:=by nlinarith only [hK,hc]
  have hCk:C.C₀≤C.C₀*C.Kout:=by nlinarith only [hK,hC]
  have hεk:C.ε₀*C.c₀≤C.ε₀*(C.c₀*C.Kout):=
    mul_le_mul_of_nonneg_left hck hε0.le
  have hPos:=surplus_cone he (mul_nonneg hc.le (zero_lt_one.trans_le hK).le) hε0.le hε
    (show 4*(C.c₀*C.Kout)≤ inner ℝ (GeneralPairs.q z) e by nlinarith only [hP])
    (show ‖GeneralPairs.q z‖≤(C.C₀*C.Kout)/4 from hN) hT hq
    (by linarith only [hγc,hck,hγ.le]) (by linarith only [hγC,hCk,hγ.le])
    (by linarith only [hγε,hεk,hγ.le])
  have hVel:=surplus_cone he hc.le hε0.le hε hV hVN hVT hw
    (by linarith only [hγc,hγ.le]) (by linarith only [hγC,hγ.le]) (by linarith only [hγε,hγ.le])
  dsimp only
  exact ⟨by simpa only [mul_assoc] using hPos,hVel⟩

/-- On the SAME measured original event, the position is physical and
w0 is the literal dimensionless frozen entry velocity. The surplus is
strictly stronger than the printed improved cone. -/
theorem eventually_actual {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (hε:C.ε₀≤1) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H → n≤N →
      BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∀turn:ℕ→Circle,Matched C r h H turn →
      let b:=BootstrapFinitePair.centers h 1 n tout
      let d:=Scales.d q L n
      let e:=((turn n*r.baseDirection:Circle):Plane)
      let w0:=-kernel (d⁻¹ • d₁ b)+kernel (d⁻¹ • d₂ b)
      (3*C.c₀*C.Kout*d≤ inner ℝ (GeneralPairs.q b) e ∧
        ‖GeneralPairs.q b‖≤3*C.C₀*C.Kout*d/8 ∧
        |inner ℝ (GeneralPairs.q b) (perp e)|≤(3*C.ε₀/8)*inner ℝ (GeneralPairs.q b) e) ∧
      (3*C.c₀≤ inner ℝ w0 e ∧ ‖w0‖≤3*C.C₀/8 ∧
        |inner ℝ w0 (perp e)|≤(3*C.ε₀/8)*inner ℝ w0 e) := by
  obtain ⟨γ,hγ,hSurplus⟩:=configuration_surplus hv hK hε
  filter_upwards [BootstrapOutgoingEntryLocalization.eventually_all_entries h3 hv B hU hδ ha hk hγ]
    with L hAll
  intro H tout N n hq h hg hn hout turn hm
  have hs:=hSurplus (turn n) (centered h 1 n tout) (hAll hg hn hout turn hm)
  let d:=Scales.d q L n
  let b:=BootstrapFinitePair.centers h 1 n tout
  let z:=centered h 1 n tout
  let e:=((turn n*r.baseDirection:Circle):Plane)
  have hd:0<d:=Scales.d_pos q L n
  have hQ:GeneralPairs.q z=d⁻¹ • GeneralPairs.q b:=by
    simp only [z,centered,b,GeneralPairs.q,m₁,m₂,Complex.real_smul]
    ring
  have hD1:d₁ z=d⁻¹ • d₁ b:=by
    simp only [z,centered,b,d₁,Complex.real_smul]
    ring
  have hD2:d₂ z=d⁻¹ • d₂ b:=by
    simp only [z,centered,b,d₂,Complex.real_smul]
    ring
  have hPhysical:GeneralPairs.q b=d • GeneralPairs.q z:=by
    rw [hQ,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  dsimp only at hs ⊢
  refine ⟨?_,?_⟩
  swap
  · have hvv:=hs.2
    change 3*C.c₀≤ inner ℝ (-kernel (d₁ z)+kernel (d₂ z)) e ∧
      ‖-kernel (d₁ z)+kernel (d₂ z)‖≤3*C.C₀/8 ∧
      |inner ℝ (-kernel (d₁ z)+kernel (d₂ z)) (perp e)|≤
        (3*C.ε₀/8)*inner ℝ (-kernel (d₁ z)+kernel (d₂ z)) e at hvv
    rw [hD1,hD2] at hvv
    exact hvv
  change 3*C.c₀*C.Kout*d≤ inner ℝ (GeneralPairs.q b) e ∧
    ‖GeneralPairs.q b‖≤3*C.C₀*C.Kout*d/8 ∧
    |inner ℝ (GeneralPairs.q b) (perp e)|≤(3*C.ε₀/8)*inner ℝ (GeneralPairs.q b) e
  rw [hPhysical,real_inner_smul_left,real_inner_smul_left,norm_smul,Real.norm_of_nonneg hd.le,
    abs_mul,abs_of_pos hd]
  have hP:=mul_le_mul_of_nonneg_left hs.1.1 hd.le
  have hN:=mul_le_mul_of_nonneg_left hs.1.2.1 hd.le
  have hT:=mul_le_mul_of_nonneg_left hs.1.2.2 hd.le
  exact ⟨by nlinarith only [hP],by nlinarith only [hN],by nlinarith only [hT]⟩

end EulerLean.Patch.BootstrapOutgoingEntryMargins
