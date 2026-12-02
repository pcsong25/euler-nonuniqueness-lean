import EulerLean.Patch.PhysicalTriggeredQuietUpperDifferenceC1
import EulerLean.Vortex.SourceShapeReferenceProjection
import EulerLean.Vortex.PhaseCovariance
import EulerLean.Vortex.ReceiverForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Source40–45,52–58: actual expanding U=X−Y projection of the signed
triggered-minus-quiet upper strain. The current pole, donor rotation,
receiver phase and actual/fixed epsilon ratio remain literal. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PhysicalUpperExpandingProjectionC1
open Set MeasureTheory Euler Vortex FullChartSmooth ConfigurationField CorrectedEnergyStatic
open SignedMoment RemoteGradient KernelGradient ReceiverCoefficient
open SourceNormalizationJetsC1 PhysicalTriggeredQuietUpperDifference
open MatchedOutgoingPhysicalGradient PhysicalNeutralGradientTails
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal

def affineU (p:FullChartSmooth.Parameters) (G:Plane→L[ℝ]Plane):ℝ:=
  (SourceShapeProjection.projected p (fun x=>G x)).2.1

private theorem affine_sub (p:FullChartSmooth.Parameters) (G H:Plane→L[ℝ]Plane):
    affineU p (G-H)=affineU p G-affineU p H:=by
  exact congrArg (fun y:SourceShapeProjection.Shape=>y.2.1)
    (SourceShapeProjection.projected_sub p (fun x=>G x) (fun x=>H x))

private theorem moment_rotation (u:ℝ→VortexState) (r α β s:ℝ):
    actualMoment u r (α+β) s=
      isometryConjugate (rotation (Circle.exp α)) (actualMoment u r β s):=by
  unfold actualMoment
  rw [isometryConjugate_smul,←secondMoment_isometry]
  congr 2
  funext i
  simp only [rotation_apply,Circle.exp_add,Circle.coe_mul]
  ring

private theorem forcing_phase (u:ℝ→VortexState) (r ψ s:ℝ):
    projection (B (actualMoment u r ψ s))=actualForcing u r (ψ+s) s:=by
  unfold actualForcing
  rw [show ψ+s=s+ψ by ring,moment_rotation,B_isometryConjugate_angle,
    isometryConjugate_rotation_add,add_neg_cancel]
  congr 1
  ext z
  simp only [isometryConjugate_apply,rotation_symm,rotation_apply,
    Circle.exp_zero,inv_one,Circle.coe_one,one_mul]

private theorem projection_smul (a:ℝ) (G:Plane→L[ℝ]Plane):
    projection (a • G)=a*projection G:=by
  simp only [projection,smul_apply,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem reference_model (u:ℝ→VortexState) (r θD θT s γ ε:ℝ)
    {z:Plane} (hz:z≠0):
    let D:=‖z‖
    let Q:=ε⁻¹ • thirdContraction z (γ^2 • actualMoment u r θD s)
    let κ:=(γ^2/D^4)/ε
    affineU ((1,0,0),(θT,0)) Q=
      κ*actualForcing u r (θD+θT+Real.pi/4-2*Complex.arg z+s) s ∧
    ‖Q‖≤|κ| * 6*‖actualMoment u r θD s‖:=by
  dsimp only
  let θl:=Complex.arg z
  have hD:‖z‖≠0:=norm_ne_zero_iff.mpr hz
  have hPolar:z=rotation (Circle.exp θl) (‖z‖:Plane):=by
    simpa only [θl,rotation_apply,Circle.coe_exp,mul_comm] using
      (Complex.norm_mul_exp_arg_mul_I z).symm
  let M:=actualMoment u r θD s
  let Q:=ε⁻¹ • thirdContraction z (γ^2 • M)
  have hAnti:∃c:Plane,Q=antiLinear c:=by
    rw [show Q=ε⁻¹ • thirdContraction z (γ^2 • M) from rfl,
      thirdContraction_eq_antiLinear hz]
    refine ⟨(ε⁻¹:ℝ) • ((star z)⁻¹^4*(-3*Complex.I*star ((γ^2 • M) 1+Complex.I*(γ^2 • M) Complex.I))),?_⟩
    ext v
    simp [antiLinear_apply,Complex.real_smul]
    ring
  obtain ⟨c,hc⟩:=hAnti
  have hsym:(Q Complex.I).re=(Q 1).im:=by rw [hc];simp [antiLinear_apply,Complex.mul_re]
  have htrace:(Q 1).re+(Q Complex.I).im=0:=by rw [hc];simp [antiLinear_apply,Complex.mul_im]
  have hRef:=SourceShapeReferenceProjection.reference_affine_u θT Q hsym htrace
  have hM: M=isometryConjugate (rotation (Circle.exp θD)) (actualMoment u r 0 s):=by
    simpa only [add_zero] using moment_rotation u r θD 0 s
  have hCov:isometryConjugate (rotation (Circle.exp (-(θT+Real.pi/4)))) Q=
      ((γ^2/‖z‖^4)/ε) • B (actualMoment u r (θD+(θT+Real.pi/4)-2*θl) s):=by
    have hh:=remote_receiver_phase ‖z‖ θD (θT+Real.pi/4) θl hD (actualMoment u r 0 s)
    rw [←hPolar] at hh
    dsimp only [Q]
    rw [isometryConjugate_smul,thirdContraction_real_smul,hM,
      isometryConjugate_smul,hh,←moment_rotation]
    simp only [add_zero,smul_smul]
    congr 1
    ring
  constructor
  · change affineU _ Q=_
    rw [affineU,hRef,hCov,projection_smul,forcing_phase]
    congr 2
    dsimp only [θl]
    ring
  · have hnorm:‖Q‖=|(γ^2/‖z‖^4)/ε| *
        ‖B (actualMoment u r (θD+(θT+Real.pi/4)-2*θl) s)‖:=by
      calc
        _=‖isometryConjugate (rotation (Circle.exp (-(θT+Real.pi/4)))) Q‖:=
          (norm_isometryConjugate _ _).symm
        _=‖((γ^2/‖z‖^4)/ε) • B (actualMoment u r (θD+(θT+Real.pi/4)-2*θl) s)‖:=congrArg norm hCov
        _=_:=by rw [norm_smul,Real.norm_eq_abs]
    change ‖Q‖≤_
    rw [hnorm]
    have hMB:‖actualMoment u r (θD+(θT+Real.pi/4)-2*θl) s‖=‖M‖:=by
      rw [show θD+(θT+Real.pi/4)-2*θl=(θT+Real.pi/4-2*θl)+θD by ring,
        moment_rotation,norm_isometryConjugate]
    exact (mul_le_mul_of_nonneg_left (norm_B_le _) (abs_nonneg _)).trans_eq (by rw [hMB];ring)

private theorem leading_phase_difference (ψ φ s:ℝ) (hs:0≤s):
    |SignedCoefficient.leadingForcing ψ s-SignedCoefficient.leadingForcing φ s|≤
      48*(Real.sqrt 2+1)*s*|ψ-φ|:=by
  unfold SignedCoefficient.leadingForcing
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤24*s)]
  have he:Real.sqrt 2*Real.cos (2*ψ-2*s)-Real.sin (2*ψ-2*s)-
      (Real.sqrt 2*Real.cos (2*φ-2*s)-Real.sin (2*φ-2*s))=
      Real.sqrt 2*(Real.cos (2*ψ-2*s)-Real.cos (2*φ-2*s))-
        (Real.sin (2*ψ-2*s)-Real.sin (2*φ-2*s)):=by ring
  rw [he]
  have hc:=Real.abs_cos_sub_cos_le (2*ψ-2*s) (2*φ-2*s)
  have hn:=Real.abs_sin_sub_sin_le (2*ψ-2*s) (2*φ-2*s)
  have hd:|(2*ψ-2*s)-(2*φ-2*s)|=2*|ψ-φ|:=by
    rw [show (2*ψ-2*s)-(2*φ-2*s)=2*(ψ-φ) by ring,abs_mul];norm_num
  rw [hd] at hc hn
  have ht:=abs_sub (Real.sqrt 2*(Real.cos (2*ψ-2*s)-Real.cos (2*φ-2*s)))
    (Real.sin (2*ψ-2*s)-Real.sin (2*φ-2*s))
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  exact (mul_le_mul_of_nonneg_left (ht.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)) hn)) (by positivity : 0≤24*s)).trans_eq (by ring)

private theorem u_component (x y:SourceShapeProjection.Shape):
    |x.2.1-y.2.1|≤‖x-y‖:=by
  exact (norm_fst_le (x-y).2).trans (norm_snd_le (x-y))

private theorem exists_affine_bound:∃C:ℝ,0<C ∧
    ∀(p q:FullChartSmooth.Parameters) (GT GQ Q:Plane→L[ℝ]Plane),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    let pref:FullChartSmooth.Parameters:=((1,0,0),(p.2.1,0))
    |affineU p GT-affineU q GQ-affineU pref Q|≤
      C*(‖GQ‖*‖p-q‖+‖GT-GQ‖*‖p-pref‖+‖GT-GQ-Q‖):=by
  obtain ⟨C,hC,hBound⟩:=SourceShapeProjection.exists_bound
  refine ⟨C,hC,?_⟩
  intro p q GT GQ Q hp hq hpξ hqξ
  dsimp only
  let pref:FullChartSmooth.Parameters:=((1,0,0),(p.2.1,0))
  have href:pref.1∈smallSaddleBox:=by norm_num [pref,smallSaddleBox]
  have hrefξ:‖pref.2.2‖≤1/16:=by norm_num [pref]
  have hD (G:Plane→L[ℝ]Plane) (x:Plane) (_hx:x∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (fun z=>G z) x:=G.differentiableAt
  have hN (G:Plane→L[ℝ]Plane) (x:Plane) (_hx:x∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fun z=>G z) x‖≤‖G‖:=by rw [G.hasFDerivAt.fderiv]
  have hOne (a b:FullChartSmooth.Parameters) (G H:Plane→L[ℝ]Plane)
      (ha:a.1∈smallSaddleBox) (hb:b.1∈smallSaddleBox) (haξ:‖a.2.2‖≤1/16) (hbξ:‖b.2.2‖≤1/16):
      |affineU a G-affineU b H|≤C*(‖G‖*‖a-b‖+‖G-H‖):=
    (u_component _ _).trans (hBound a b (fun x=>G x) (fun x=>H x) ‖G‖ ‖G-H‖
      ha hb haξ hbξ (hD G) (hN G) (hD (G-H)) (hN (G-H)))
  have hQuiet:=hOne p q GQ GQ hp hq hpξ hqξ
  have hChart:=hOne p pref (GT-GQ) (GT-GQ) hp href hpξ hrefξ
  have hError:=hOne pref pref (GT-GQ) Q href href hrefξ hrefξ
  simp only [sub_self,norm_zero,mul_zero,zero_add,add_zero] at hQuiet hChart hError
  have he:affineU p GT-affineU q GQ-affineU pref Q=
      (affineU p GQ-affineU q GQ)+(affineU p (GT-GQ)-affineU pref (GT-GQ))+
        (affineU pref (GT-GQ)-affineU pref Q):=by rw [affine_sub,affine_sub];ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hQuiet hChart) hError).trans_eq (by ring))

private theorem moment_norm {K a:ℝ} (hK:16≤K) (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hf:∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (hdir:OutgoingAsymptotics.outDirection u=1)
    (r θ s:ℝ) (hr:0<r) (hs:0≤s):
    ‖actualMoment u r θ s‖≤r*(4*‖OutgoingAsymptotics.midpointLimit u‖+4224/K)+4*s:=by
  have hRem:=actual_scaled_rotated_moment_remainder_bound ha hK hu hf hA hV hU hC hR θ r hr s hs
  rw [hdir] at hRem
  let e:=rotation (Circle.exp θ) (1:Plane)
  have he:‖e‖=1:=by simp [e]
  have hperp:‖perp e‖=1:=by simpa only [perp,norm_mul,Complex.norm_I,one_mul] using he
  have hmode:‖modeTensor e‖≤2:=by
    simpa only [modeTensor,norm_tensor,he,hperp,one_mul,one_add_one_eq_two] using
      norm_add_le (tensor e (perp e)) (tensor (perp e) e)
  have hlead:‖(2*s) • modeTensor e‖≤4*s:=by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*s)]
    exact (mul_le_mul_of_nonneg_left hmode (by positivity)).trans_eq (by ring)
  have hh:=norm_add_le (actualMoment u r θ s-(2*s) • modeTensor e) ((2*s) • modeTensor e)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hRem hlead)

/-- The actual signed affine U projection at BOTH true physical receiver
means. The prescribed psi is arbitrary and fixed externally; its actual
phase mismatch and the true radial epsilon ratio remain in the error. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀
    {T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K ta sout S E CI CB : ℝ}
    {N n : ℕ} (_hn : n+1 ≤ N) (_hL : Real.log 8 ≤ L)
    {Ω : ℝ → Plane → ℝ} {μT μQ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {rot : Circle}
    (_hStage : PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K
      N n Ω μT u ta sout S E rot)
    {aRef:ℝ} (_haRef:aRef<0) (_hK:16≤K)
    (_hu:∀t∈Ioi aRef,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1)
    (v : ℝ) (_hv : v ∈ Icc (0 : ℝ) S),
    let τD := Scales.tau q L (n+1)
    let τR := Scales.tau q L n
    let te := time ta τD sout
    let t := time te τD v
    let XT:=SourceRigidResidual.mean (fun i=>center (μT n i t))
    let XQ:=SourceRigidResidual.mean (fun i=>center (μQ n i t))
    let dR := Scales.d q L n
    let σ := Scales.sigma q L n
    let γ := Scales.Gamma q L (n+1)/Scales.Gamma q L n
    let r := Scales.timeRatio q L n
    let ε := Scales.epsilon q L n
    let Z := TransportedCanonicalReference.reference T Ω
    let cExt := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (n+1)) (μT (n+1)) te
    let z := dR⁻¹ • XT-dR⁻¹ • cExt t
    let D := ‖z‖
    let V := canonicalVelocity (ClusterEnergy.vorticity (fun i => Scales.Gamma q L (n+1)*strength i)
      (fun i => μT (n+1) i t))
    let UT := HierarchyNormalizedRemoteSplit.upper q L N n strength μT t
    let UD := HierarchyNormalizedRemoteSplit.upper q L N (n+1) strength μT t
    let UQ := HierarchyNormalizedRemoteSplit.upper q L N n strength μQ t
    let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg (rot : Plane)) (r*v))
    let Cmom := (6*K+10)*Cgrow+2*Cpair
    let Cabs := 19200*K^2+2048*Cpair*(5*K+1)
    let s := r*v
    let age := t/τR
    let rem := Cabs*(σ+(γ/σ)*s)/D*((r+s)+r*(Scales.eta q L (n+1))^2)
    let mom := 6*Cmom*(E*(r+s)+320*(τR*Scales.h L^Scales.beta q)*(r*s+s^2))
    let imp := 1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L n)^2*(r*age+age^2)
    let rDeep := Scales.tau q L (n+2)/τR
    let GDeep := Scales.radialRatio L (n+1)^(2*Scales.nu q)
    let HDeep := Scales.radialRatio L n^(Scales.nu q-3)*GDeep
    let ADeep := CI*(Scales.positionRatio q L n)^2*HDeep*(rDeep*age+age^2)
    let PDeep := CB*GDeep*(rDeep+age)
    let AQuiet := impulseConstant*(Scales.positionRatio q L n)^2*(r*age+age^2)
    let PQuiet := costConstant*r
    XT ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) →
    (∀ i, MemLp (μT (n+1) i t) 1 volume) →
    (∀ i, MemLp (μT (n+1) i t) 3 volume) →
    DeepEstimate q L CI CB t N n μT XT → QuietEstimate q L t N n μQ →
      (HasFDerivAt UT (fderiv ℝ V XT+fderiv ℝ UD XT) XT ∧
      HasFDerivAt UQ (fderiv ℝ UQ XQ) XQ ∧
      fderiv ℝ UT XT = fderiv ℝ V XT+fderiv ℝ UD XT ∧
      ‖τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)-Q‖/ε ≤
        16*(rem+mom+imp)+(32*ADeep+192*PDeep)+(32*AQuiet+192*PQuiet)) ∧
    ∀(pT pQ:FullChartSmooth.Parameters),pT.1∈smallSaddleBox→pQ.1∈smallSaddleBox→
      ‖pT.2.2‖≤1/16→‖pQ.2.2‖≤1/16→∀ψ:ℝ,
    let pref:FullChartSmooth.Parameters:=((1,0,0),(pT.2.1,0))
    let κ:=(γ^2/D^4)/ε
    let ψeff:=Complex.arg (rot:Plane)+pT.2.1+Real.pi/4-2*Complex.arg z+s
    let Rfield:=16*(rem+mom+imp)+(32*ADeep+192*PDeep)+(32*AQuiet+192*PQuiet)
    let Rquiet:=32*AQuiet+192*PQuiet
    let Cref:=4*‖OutgoingAsymptotics.midpointLimit u‖+4224/K
    affineU pref (ε⁻¹ • Q)=κ*actualForcing u r ψeff s ∧
    |affineU pT ((τR/ε) • fderiv ℝ UT XT)-
        affineU pQ ((τR/ε) • fderiv ℝ UQ XQ)-SignedCoefficient.leadingForcing ψ s|≤
      C*(Rquiet*‖pT-pQ‖+(Rfield+κ*6*(r*Cref+4*s))*‖pT-pref‖+Rfield)+
      κ*(36*r*Cref+48*(Real.sqrt 2+1)*s*|ψeff-ψ|)+
      |κ-1| *(24*(Real.sqrt 2+1)*s):=by
  obtain ⟨C,hC,hAffine⟩:=exists_affine_bound
  refine ⟨C,hC,?_⟩
  intro T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K ta sout S E CI CB N n hn hL
    Ω μT μQ u rot hStage aRef haRef hK hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir v hv
  dsimp only
  let τD:=Scales.tau q L (n+1)
  let τR:=Scales.tau q L n
  let te:=time ta τD sout
  let t:=time te τD v
  let dR:=Scales.d q L n
  let XT:=SourceRigidResidual.mean (fun i=>center (μT n i t))
  let XQ:=SourceRigidResidual.mean (fun i=>center (μQ n i t))
  let γ:=Scales.Gamma q L (n+1)/Scales.Gamma q L n
  let r:=Scales.timeRatio q L n
  let ε:=Scales.epsilon q L n
  let cExt:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (n+1)) (μT (n+1)) te
  let z:=dR⁻¹ • XT-dR⁻¹ • cExt t
  let D:=‖z‖
  let UT:=HierarchyNormalizedRemoteSplit.upper q L N n strength μT t
  let UQ:=HierarchyNormalizedRemoteSplit.upper q L N n strength μQ t
  let s:=r*v
  let M:=actualMoment u r (Complex.arg (rot:Plane)) s
  let Q:=thirdContraction z (γ^2 • M)
  intro hXT h1 h3 hDeep hQuiet
  have hXQ:XQ∈Metric.closedBall XQ (2*dR):=by
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) (Scales.d_pos q L n).le)
  have hDiff:=signed_difference_at_closed_stage hn hL hStage v hv XT XQ hXT hXQ h1 h3 hDeep hQuiet
  refine ⟨hDiff,?_⟩
  intro pT pQ hpT hpQ hξT hξQ ψ
  let pref:FullChartSmooth.Parameters:=((1,0,0),(pT.2.1,0))
  let κ:=(γ^2/D^4)/ε
  let ψeff:=Complex.arg (rot:Plane)+pT.2.1+Real.pi/4-2*Complex.arg z+s
  let Cref:=4*‖OutgoingAsymptotics.midpointLimit u‖+4224/K
  let Rfield:=16*((19200*K^2+2048*Cpair*(5*K+1))*
      (Scales.sigma q L n+(γ/Scales.sigma q L n)*s)/D*((r+s)+r*(Scales.eta q L (n+1))^2)+
      6*((6*K+10)*Cgrow+2*Cpair)*(E*(r+s)+320*(τR*Scales.h L^Scales.beta q)*(r*s+s^2))+
      1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L n)^2*(r*(t/τR)+(t/τR)^2))+
      (32*(CI*(Scales.positionRatio q L n)^2*(Scales.radialRatio L n^(Scales.nu q-3)*
        Scales.radialRatio L (n+1)^(2*Scales.nu q))*(Scales.tau q L (n+2)/τR*(t/τR)+(t/τR)^2))+
        192*(CB*Scales.radialRatio L (n+1)^(2*Scales.nu q)*(Scales.tau q L (n+2)/τR+t/τR)))+
      (32*(impulseConstant*(Scales.positionRatio q L n)^2*(r*(t/τR)+(t/τR)^2))+192*(costConstant*r))
  let Rquiet:=32*(impulseConstant*(Scales.positionRatio q L n)^2*(r*(t/τR)+(t/τR)^2))+192*(costConstant*r)
  let GT:Plane→L[ℝ]Plane:=(τR/ε) • fderiv ℝ UT XT
  let GQ:Plane→L[ℝ]Plane:=(τR/ε) • fderiv ℝ UQ XQ
  let Qn:Plane→L[ℝ]Plane:=ε⁻¹ • Q
  have hτ:0<τR:=Scales.tau_pos q L n
  have hε:0<ε:=Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q n
  have hr:0<r:=Scales.timeRatio_pos q L n
  have hs:0≤s:=mul_nonneg hr.le hv.1
  have hAt:=hStage.2.2 v hv XT hXT
  have hD:0<D:=hAt.2.2.2.1
  have hz:z≠0:=norm_pos_iff.mp hD
  have hκ:0≤κ:=by dsimp only [κ];positivity
  have hEQ:GT-GQ-Qn=ε⁻¹ • (τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)-Q):=by
    simp only [GT,GQ,Qn,smul_sub,smul_smul,div_eq_mul_inv]
    rw [mul_comm τR]
  have hError:‖GT-GQ-Qn‖≤Rfield:=by
    rw [hEQ,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc
      _=‖τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)-Q‖/ε:=by ring
      _≤Rfield:=hDiff.2.2.2
  have hQuietNorm:‖GQ‖≤Rquiet:=by
    dsimp only [GQ]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hτ.le hε.le)]
    have hqq:=(hQuiet XQ hXQ).2.2.2.1
    calc
      _=τR*‖fderiv ℝ UQ XQ‖/ε:=by ring
      _≤Rquiet:=hqq
  have hRef:=reference_model u r (Complex.arg (rot:Plane)) pT.2.1 s γ ε hz
  refine ⟨hRef.1,?_⟩
  have hMoment:=moment_norm hK haRef u (fun w hw=>(hu w hw).2) (fun w hw=>(hu w hw).1)
    hA₀ hV₀ hU₀ hC₀ hR₀ hDir r (Complex.arg (rot:Plane)) s hr hs
  have hQnorm:‖Qn‖≤κ*6*(r*Cref+4*s):=by
    have hh:=hRef.2
    rw [abs_of_nonneg hκ] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hMoment (by positivity))
  have hGD:‖GT-GQ‖≤Rfield+κ*6*(r*Cref+4*s):=by
    have hh:=norm_add_le (GT-GQ-Qn) Qn
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add hError hQnorm)
  have hChart:=hAffine pT pQ GT GQ Qn hpT hpQ hξT hξQ
  have hChartPay:|affineU pT GT-affineU pQ GQ-affineU pref Qn|≤
      C*(Rquiet*‖pT-pQ‖+(Rfield+κ*6*(r*Cref+4*s))*‖pT-pref‖+Rfield):=by
    apply hChart.trans
    gcongr
  have hForce:=actual_forcing_error haRef hK (fun w hw=>(hu w hw).2) (fun w hw=>(hu w hw).1)
    hA₀ hV₀ hU₀ hC₀ hR₀ hDir ψeff r hr s hs
  have hPhase:=leading_phase_difference ψeff ψ s hs
  have hSize:=abs_leadingForcing_le ψ s hs
  have hModel:|affineU pref Qn-SignedCoefficient.leadingForcing ψ s|≤
      κ*(36*r*Cref+48*(Real.sqrt 2+1)*s*|ψeff-ψ|)+
      |κ-1| *(24*(Real.sqrt 2+1)*s):=by
    rw [hRef.1]
    have he:κ*actualForcing u r ψeff s-SignedCoefficient.leadingForcing ψ s=
        κ*(actualForcing u r ψeff s-SignedCoefficient.leadingForcing ψeff s)+
        κ*(SignedCoefficient.leadingForcing ψeff s-SignedCoefficient.leadingForcing ψ s)+
        (κ-1)*SignedCoefficient.leadingForcing ψ s:=by ring
    rw [he]
    have htri (a b c:ℝ):|a+b+c|≤|a|+|b|+|c|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have ht:=htri (κ*(actualForcing u r ψeff s-SignedCoefficient.leadingForcing ψeff s))
      (κ*(SignedCoefficient.leadingForcing ψeff s-SignedCoefficient.leadingForcing ψ s))
      ((κ-1)*SignedCoefficient.leadingForcing ψ s)
    simp only [abs_mul,abs_of_nonneg hκ] at ht
    exact ht.trans ((add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hForce hκ) (mul_le_mul_of_nonneg_left hPhase hκ))
      (mul_le_mul_of_nonneg_left hSize (abs_nonneg _))).trans_eq (by dsimp only [Cref];ring))
  exact (abs_sub_le (affineU pT GT-affineU pQ GQ) (affineU pref Qn)
    (SignedCoefficient.leadingForcing ψ s)).trans ((add_le_add hChartPay hModel).trans_eq (by ring))

end EulerLean.Patch.PhysicalUpperExpandingProjectionC1
