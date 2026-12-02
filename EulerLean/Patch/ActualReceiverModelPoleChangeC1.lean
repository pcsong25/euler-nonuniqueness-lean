import EulerLean.Patch.ActualReceiverMeanMomentOriginWeightedC1
import EulerLean.Vortex.ThirdContractionTensorStability

/-! Page44--45: moving the kernel expansion point for the SAME
signed quadrupole model. Tensor-origin correction318 is a distinct term. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverModelPoleChangeHelper
open Set Filter MeasureTheory Euler Vortex KernelGradient
open ConfigurationField CanonicalSpatialRescaling
open Vortex.SignedMoment Vortex.RemoteGradient Vortex.ReceiverCoefficient
open scoped ENNReal Topology

private theorem fourth_power_difference {a b:Plane} {R:ℝ} (hR:0≤R)
    (ha:‖a‖≤R) (hb:‖b‖≤R):‖a^4-b^4‖≤4*R^3*‖a-b‖:=by
  have he:a^4-b^4=(a-b)*(a^3+a^2*b+a*b^2+b^3):=by ring
  have hp:‖a^3+a^2*b+a*b^2+b^3‖≤4*R^3:=by
    calc
      _≤‖a^3+a^2*b+a*b^2‖+‖b^3‖:=norm_add_le _ _
      _≤(‖a^3+a^2*b‖+‖a*b^2‖)+‖b^3‖:=add_le_add (norm_add_le _ _) le_rfl
      _≤((‖a^3‖+‖a^2*b‖)+‖a*b^2‖)+‖b^3‖:=by gcongr;exact norm_add_le _ _
      _≤(R^3+R^2*R+R*R^2)+R^3:=by simp only [norm_pow,norm_mul];gcongr
      _=4*R^3:=by ring
  rw [he,norm_mul]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem inverse_four_difference {x v:Plane} {D:ℝ} (hD:0<D)
    (hx:‖x‖=D) (hv:‖v‖≤D/2):
    x≠0 ∧ x-v≠0 ∧ ‖(star x)⁻¹^4-(star (x-v))⁻¹^4‖≤64*‖v‖/D^5:=by
  have hLow:D/2≤‖x-v‖:=by have hh:=norm_sub_norm_le x v;rw[hx]at hh;linarith
  have hx0:x≠0:=norm_pos_iff.mp (hx ▸ hD)
  have hy0:x-v≠0:=norm_pos_iff.mp ((half_pos hD).trans_le hLow)
  have ha:‖(star x)⁻¹‖≤2/D:=by
    simp only [norm_inv,norm_star,hx]
    exact (inv_anti₀ (half_pos hD) (by linarith : D/2≤D)).trans_eq (by field_simp)
  have hb:‖(star (x-v))⁻¹‖≤2/D:=by
    simp only [norm_inv,norm_star]
    exact (inv_anti₀ (half_pos hD) hLow).trans_eq (by field_simp)
  have hDiff:‖(star x)⁻¹-(star (x-v))⁻¹‖≤2*‖v‖/D^2:=by
    have he:=dist_inv_inv₀ (star_ne_zero.mpr hx0) (star_ne_zero.mpr hy0)
    simp only [dist_eq_norm,←star_sub,norm_star,hx,sub_sub_cancel] at he
    rw [he]
    calc
      _≤‖v‖/(D*(D/2)):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hLow hD.le)
      _=2*‖v‖/D^2:=by field_simp
  refine ⟨hx0,hy0,?_⟩
  exact (fourth_power_difference (show 0≤2/D by positivity) ha hb).trans
    ((mul_le_mul_of_nonneg_left hDiff (by positivity : 0≤4*(2/D)^3)).trans_eq (by field_simp;ring))

private theorem contraction_pole_difference {x v:Plane} {D:ℝ} (hD:0<D)
    (hx:‖x‖=D) (hv:‖v‖≤D/2) (M:Plane→L[ℝ]Plane):
    x≠0 ∧ x-v≠0 ∧
      ‖thirdContraction x M-thirdContraction (x-v) M‖≤384*‖v‖*‖M‖/D^5:=by
  obtain ⟨hx0,hy0,hInv⟩:=inverse_four_difference hD hx hv
  refine ⟨hx0,hy0,?_⟩
  rw [thirdContraction_eq_antiLinear hx0,thirdContraction_eq_antiLinear hy0,←antiLinear_sub]
  have he:((star x)⁻¹^4*(-3*Complex.I*star (M 1+Complex.I*M Complex.I))-
      (star (x-v))⁻¹^4*(-3*Complex.I*star (M 1+Complex.I*M Complex.I)))=
      ((star x)⁻¹^4-(star (x-v))⁻¹^4)*(-3*Complex.I*star (M 1+Complex.I*M Complex.I)):=by ring
  rw [he,norm_antiLinear,norm_mul]
  have hB:‖-3*Complex.I*star (M 1+Complex.I*M Complex.I)‖≤6*‖M‖:=by
    simpa only [B_eq_antiLinear,norm_antiLinear] using norm_B_le M
  exact (mul_le_mul hInv hB (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem actual_model_norm {K aRef C₀:ℝ} {u:ℝ→VortexState}
    (hsource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u)
    {σ γ:ℝ} (hσ:0<σ) (hγ:0<γ) (θ:ℝ) {s:ℝ} (hs:0≤s):
    let r:=σ^2/γ
    0≤C₀ ∧ ‖actualMoment u r θ s‖≤C₀*r+4*s:=by
  dsimp only
  have hP:=hsource.2.2.2.2.2.2.2.1 σ γ hσ hγ θ
  have hAt:=hP.2.2.2.2.2 s hs
  have hRem:=hAt.2.2.1
  have hr:0<σ^2/γ:=div_pos (sq_pos_of_pos hσ) hγ
  have hC0:0≤C₀:=nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hRem) hr
  let e:=rotation (Circle.exp θ) 1
  have he:‖e‖=1:=by simp [e]
  have hPerp:‖perp e‖=1:=by simpa only [perp,norm_mul,Complex.norm_I,one_mul] using he
  have hMode:‖modeTensor e‖≤2:=by
    have hh:=norm_add_le (tensor e (perp e)) (tensor (perp e) e)
    simpa only [modeTensor,norm_tensor,he,hPerp,one_mul,one_add_one_eq_two] using hh
  have hLead:‖(2*s) • modeTensor e‖≤4*s:=by
    rw[norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*s)]
    exact (mul_le_mul_of_nonneg_left hMode (by positivity)).trans_eq (by ring)
  have hh:=norm_add_le (actualMoment u (σ^2/γ) θ s-(2*s) • modeTensor e) ((2*s) • modeTensor e)
  rw [sub_add_cancel] at hh
  exact ⟨hC0,hh.trans (add_le_add hRem hLead)⟩

private theorem epsilon_comparison {q L Dact:ℝ} {k:ℕ} (hL:0<L) (hD:0<Dact)
    (hLow:Scales.R L k/2≤Dact*Scales.d q L k):
    let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
    0<Scales.epsilon q L k ∧ 0<γ^2/Dact^4 ∧
      γ^2/Dact^4≤16*Scales.epsilon q L k:=by
  dsimp only
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  have hγ:0<γ:=div_pos (Scales.Gamma_pos q L (k+1)) (Scales.Gamma_pos q L k)
  have hNom:0<Scales.D q L k:=Scales.D_pos hL q k
  have hRatio:Scales.sigma q L k^(2*Scales.beta q)=γ^2:=by
    dsimp only [γ]
    rw [Scales.Gamma_succ_div_Gamma,show 2*Scales.beta q=Scales.beta q*2 by ring,
      Real.rpow_mul (Scales.sigma_pos q L k).le,Real.rpow_two]
  have hE:Scales.epsilon q L k=γ^2/(Scales.D q L k)^4:=by
    rw [Scales.epsilon,hRatio,zpow_neg,zpow_ofNat]
    rfl
  have hNomBound:Scales.D q L k≤2*Dact:=by
    rw [Scales.D]
    apply (div_le_iff₀ (Scales.d_pos q L k)).mpr
    have hNext:0≤Scales.R L (k+1):=(Scales.R_pos L (k+1)).le
    linarith only [hLow,hNext]
  have hPow:(Scales.D q L k)^4≤(2*Dact)^4:=pow_le_pow_left₀ hNom.le hNomBound 4
  refine ⟨Scales.epsilon_pos hL q k,by positivity,?_⟩
  rw [hE]
  calc
    γ^2/Dact^4≤(16*γ^2)/(Scales.D q L k)^4:=by
      apply (div_le_div_iff₀ (pow_pos hD 4) (pow_pos hNom 4)).mpr
      calc
        γ^2*(Scales.D q L k)^4≤γ^2*(2*Dact)^4:=mul_le_mul_of_nonneg_left hPow (sq_nonneg γ)
        _=(16*γ^2)*Dact^4:=by ring
    _=16*(γ^2/(Scales.D q L k)^4):=by ring


theorem normalized_actual_model {q L D K aRef C₀:ℝ} {k:ℕ} {u:ℝ→VortexState}
    (hL:0<L) (hsource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u)
    {x v:Plane} (hD:0<D) (hx:‖x‖=D) (hv:‖v‖≤D/2)
    (hLow:Scales.R L k/2≤D*Scales.d q L k) (θ:ℝ) {s:ℝ} (hs:0≤s):
    let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
    let r:=Scales.timeRatio q L k
    let M:=γ^2 • actualMoment u r θ s
    x≠0 ∧ x-v≠0 ∧
      ‖thirdContraction x M-thirdContraction (x-v) M‖/Scales.epsilon q L k≤
        6144*(‖v‖/D)*(C₀*r+4*s):=by
  dsimp only
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let σ:=Scales.sigma q L k
  let r:=Scales.timeRatio q L k
  let A:=C₀*r+4*s
  have hγ:0<γ:=div_pos (Scales.Gamma_pos q L (k+1)) (Scales.Gamma_pos q L k)
  have hr:0<r:=Scales.timeRatio_pos q L k
  have hrEq:r=σ^2/γ:=by
    dsimp only [r,Scales.timeRatio,Scales.tau,σ,Scales.sigma,γ]
    field_simp [(Scales.Gamma_pos q L k).ne',(Scales.Gamma_pos q L (k+1)).ne',
      (Scales.d_pos q L k).ne',(Scales.d_pos q L (k+1)).ne']
  have hm:=actual_model_norm hsource (Scales.sigma_pos q L k) hγ θ hs
  rw [←hrEq] at hm
  have hC0:0≤C₀:=hm.1
  have hA:0≤A:=by dsimp only[A];positivity
  have hM:‖γ^2 • actualMoment u r θ s‖≤γ^2*A:=by
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg γ)]
    exact mul_le_mul_of_nonneg_left hm.2 (sq_nonneg γ)
  obtain ⟨hx0,hy0,hDiff⟩:=contraction_pole_difference hD hx hv (γ^2 • actualMoment u r θ s)
  have hE:=epsilon_comparison hL hD hLow
  have hPay:γ^2/D^4/Scales.epsilon q L k≤16:=
    (div_le_iff₀ hE.1).mpr (by simpa only[mul_comm]using hE.2.2)
  refine ⟨hx0,hy0,?_⟩
  calc
    _≤(384*‖v‖*(γ^2*A)/D^5)/Scales.epsilon q L k:=by
      apply div_le_div_of_nonneg_right _ hE.1.le
      exact hDiff.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by positivity)) (pow_nonneg hD.le 5))
    _=(384*(‖v‖/D)*A)*(γ^2/D^4/Scales.epsilon q L k):=by field_simp
    _≤(384*(‖v‖/D)*A)*16:=mul_le_mul_of_nonneg_left hPay (by positivity)
    _=6144*(‖v‖/D)*(C₀*r+4*s):=by dsimp only[A];ring

private theorem actual_model_continuous {K aRef C₀ r U:ℝ} {u:ℝ→VortexState}
    (ha:aRef<0) (hr:0<r)
    (hsource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u) (θ:ℝ):
    ContinuousOn (actualMoment u r θ) (Icc (0:ℝ) U):=by
  have hut:ContinuousOn (fun s:ℝ=>u (s/r)) (Icc (0:ℝ) U):=by
    apply (show ContinuousOn u (Ioi aRef) from
      fun t ht=>(hsource.1 t ht).2.continuousAt.continuousWithinAt).comp
      (continuous_id.div_const r).continuousOn
    intro s hs
    exact ha.trans_le (div_nonneg hs.1 hr.le)
  have htensor:Continuous (fun z:Plane=>tensor z z):=
    (InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id
  have hy (i:Fin 4):ContinuousOn (fun s=>rotation (Circle.exp θ)
      (ConfigurationField.centralState (u (s/r)).1 (u (s/r)).2 i)) (Icc (0:ℝ) U):=by
    fin_cases i
    · simpa [ConfigurationField.centralState,CenteredGeometry.points,Function.comp_def] using
        (rotation (Circle.exp θ):Plane→L[ℝ]Plane).continuous.comp_continuousOn hut.fst
    · simpa [ConfigurationField.centralState,CenteredGeometry.points,Function.comp_def] using
        (rotation (Circle.exp θ):Plane→L[ℝ]Plane).continuous.comp_continuousOn hut.fst.neg
    · simpa [ConfigurationField.centralState,CenteredGeometry.points,Function.comp_def] using
        (rotation (Circle.exp θ):Plane→L[ℝ]Plane).continuous.comp_continuousOn hut.snd
    · simpa [ConfigurationField.centralState,CenteredGeometry.points,Function.comp_def] using
        (rotation (Circle.exp θ):Plane→L[ℝ]Plane).continuous.comp_continuousOn hut.snd.neg
  change ContinuousOn (fun s=>r • secondMoment (fun i=>rotation (Circle.exp θ)
    (ConfigurationField.centralState (u (s/r)).1 (u (s/r)).2 i))) (Icc (0:ℝ) U)
  simp_rw [secondMoment_eq]
  exact ((((htensor.comp_continuousOn (hy 0)).add (htensor.comp_continuousOn (hy 1))).sub
    (htensor.comp_continuousOn (hy 2))).sub (htensor.comp_continuousOn (hy 3))).const_smul r

def modelPoleQuotient (T q L:ℝ) (k:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (u:ℝ→VortexState) (θ te s:ℝ):ℝ:=
  let t:=Patch.SourceNormalizationJetsC1.time te (Scales.tau q L k) s
  let x:=(Scales.d q L k)⁻¹ • ActualReceiverMeanFixedEpsilonDipoleHelper.meanObserver q L k μ te s
  let b:=(Scales.d q L k)⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω
    (Scales.Gamma q L (k+1)) (μ (k+1)) te t
  let c:=ActualReceiverMeanMomentOriginWeightedHelper.donorCenter q L k μ te s
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let M:=γ^2 • actualMoment u (Scales.timeRatio q L k) θ s
  ‖thirdContraction (x-b) M-thirdContraction (x-c) M‖/Scales.epsilon q L k

open SourceNormalizationJetsC1 ActualReceiverMeanFixedEpsilonDipoleHelper
open ActualCurrentDipoleWeightedHelper ActualReceiverMeanMomentOriginWeightedHelper
open TriggeredOutgoingFullAgeImpulseHelper CurrentWeightedDifferenceIntegral
open QuietHierarchyEulerParameterFamily (Parameters)

theorem weighted_model_pole_at_mean {lambda:ℝ} (hlambda:0<lambda):
    ∃C>0,∃W>0,∀{T q L B δ Tplus Cgeometry K ta S U rn ap Rpair Cpair Cgrow E aRef C₀:ℝ}
      {N k:ℕ} {hq0:1<q}
      (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
      (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
      (_hSmall:136*Scales.h L^Scales.beta q<δ) (_hta:0≤ta) (_hS:0<S)
      (_hnN:k+1≤N) (p:Parameters q L B N) {u:ℝ→VortexState} (_ha:aRef<0)
      (_hsource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K aRef C₀ u)
      {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
      (_he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ sout:ℝ) (_hSout:0≤sout)
      (_hEnd:time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S≤T)
      (_hU:0≤U) (_hUS:U≤Scales.timeRatio q L k*S) (_hCg:0≤Cgrow) (_hE:E≤1) (rot:Circle),
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let Ω:=(e ψ).vorticity
      let te:=time ta (Scales.tau q L (k+1)) sout
      let Z:=TransportedCanonicalReference.reference T Ω
      let X:=meanObserver q L k μ te
      let J:=quotient T q L k Ω μ te X
      let F:=fixedQuotient T q L k Ω μ te
      let c:=donorCenter q L k μ te
      let b:=fun s=>(Scales.d q L k)⁻¹ •
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
          (time te (Scales.tau q L k) s)
      let z:=fun s=>(Scales.d q L k)⁻¹ • X s-b s
      let G:=originQuotient T q L k Ω μ te
      ∀(_hStage:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N (k+1) Ω μ u rot)
        (_hFull:FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ)
        (_hcarrier:∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
          x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
        (a:ℝ→ℝ) (_hA:Integrable a ((volume:Measure ℝ).restrict (Icc 0 U)))
        (_hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 U)),lambda/2≤a s),
      (
      (
        (FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ ∧
          ContinuousOn J (Icc (0:ℝ) U) ∧
          Integrable J ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
          Integrable (fun s=>weight a s*J s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
          (∫s in 0..U,weight a s*J s)≤(1024*fullAgeConstant Cgeometry K*Real.exp 64*C)*
            (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2) ∧
        AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ k)) 0 T ∧
        ContinuousOn X (Icc (0:ℝ) U) ∧
        (∀s∈Icc (0:ℝ) U,X s∈Metric.closedBall
          (Z (time te (Scales.tau q L k) s)+(Scales.R L k:Plane)) (δ*Scales.R L k)) ∧
        (∀s∈Icc (0:ℝ) U,F s≤16*J s) ∧
        ContinuousOn F (Icc (0:ℝ) U) ∧
        Integrable F ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        Integrable (fun s=>weight a s*F s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        (∫s in 0..U,weight a s*F s)≤(16384*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2      ) ∧
      AbsolutelyContinuousOnInterval (SourceMeanCenter.center (μ (k+1))) 0 T ∧
      ContinuousOn c (Icc (0:ℝ) U) ∧
      (∀s∈Icc (0:ℝ) U,
        let t:=time te (Scales.tau q L k) s
        let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
        let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i)
          (fun i=>density (Scales.d q L k) 1 (μ (k+1) i t))
        0<‖z s‖ ∧
        Integrable (fun y:Plane=>ω y • y) volume ∧
        Integrable (fun y:Plane=>ω y • tensor (y-b s) (y-b s)) volume ∧
        Integrable (fun y:Plane=>ω y • tensor (y-c s) (y-c s)) volume ∧
        originOperator T q L k Ω μ te s=
          antiLinear (6*Complex.I*star (c s-b s)*star (receiverImpulse q L k μ t)/(star (z s))^4) ∧
        G s=3*(‖c s-b s‖/‖z s‖)*F s ∧
        ‖c s-b s‖/‖z s‖≤6*δ*(Scales.R L (k+1)/Scales.R L k)) ∧
      ContinuousOn G (Icc (0:ℝ) U) ∧
      Integrable G ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
      Integrable (fun s=>weight a s*G s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
      (∫s in 0..U,weight a s*G s)≤
        (294912*δ*(Scales.R L (k+1)/Scales.R L k)*fullAgeConstant Cgeometry K*Real.exp 64*C)*
          (Scales.positionRatio q L k)^2*(1+te/Scales.tau q L k)^2      ) ∧ ∀(θ:ℝ) (_hAngle:rot=Circle.exp θ),
        let r:=Scales.timeRatio q L k
        let H:=modelPoleQuotient T q L k Ω μ u θ te
        0≤C₀ ∧ ContinuousOn (actualMoment u r θ) (Icc (0:ℝ) U) ∧
        (∀s∈Icc (0:ℝ) U,
          z s≠0 ∧ (Scales.d q L k)⁻¹ • X s-c s≠0 ∧
          ‖actualMoment u r θ s‖≤C₀*r+4*s ∧
          H s≤36864*δ*(Scales.R L (k+1)/Scales.R L k)*(C₀*r+4*s)) ∧
        ContinuousOn H (Icc (0:ℝ) U) ∧
        Integrable H ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        Integrable (fun s=>weight a s*H s) ((volume:Measure ℝ).restrict (Icc 0 U)) ∧
        (∫s in 0..U,weight a s*H s)≤147456*δ*(Scales.R L (k+1)/Scales.R L k)*W*(C₀+4):=by
  obtain ⟨C,hC,hOld⟩:=weighted_origin_at_mean hlambda
  obtain ⟨W,hW,hWeight⟩:=FullAgeQuadraticWeightedCostHelper.bounds hlambda
  refine ⟨C,hC,W,hW,?_⟩
  intro T q L B δ Tplus Cgeometry K ta S U rn ap Rpair Cpair Cgrow E aRef C₀ N k hq0
    hT hT1 hq hL hScale hδ hδmax hSmall hta hS hnN p u ha hsource e he ψ sout hsout hEnd hU hUS hCg hE rot
  dsimp only
  intro hStage hFull hcarrier a hA hLower
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=(e ψ).vorticity
  let te:=time ta (Scales.tau q L (k+1)) sout
  let τR:=Scales.tau q L k
  let τD:=Scales.tau q L (k+1)
  let r:=Scales.timeRatio q L k
  let γ:=Scales.Gamma q L (k+1)/Scales.Gamma q L k
  let σ:=Scales.sigma q L k
  let ρ:=Scales.R L (k+1)/Scales.R L k
  let f:=fun s:ℝ=>time te τR s
  let Z:=TransportedCanonicalReference.reference T Ω
  let X:=meanObserver q L k μ te
  let c:=donorCenter q L k μ te
  let ext:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (k+1)) (μ (k+1)) te
  let b:=fun s:ℝ=>(Scales.d q L k)⁻¹ • ext (f s)
  let z:=fun s:ℝ=>(Scales.d q L k)⁻¹ • X s-b s
  let y:=fun s:ℝ=>(Scales.d q L k)⁻¹ • X s-c s
  let v:=fun s:ℝ=>c s-b s
  let D:=fun s:ℝ=>‖z s‖
  have hBase:=hOld hT hT1 hq hL hScale hδ hδmax hSmall hta hS hnN p ha hsource he ψ sout hsout
    hEnd hU hUS hCg hE rot hStage hFull hcarrier a hA hLower
  refine ⟨hBase,?_⟩
  intro θ hAngle
  let H:=modelPoleQuotient T q L k Ω μ u θ te
  let M:=fun s:ℝ=>γ^2 • actualMoment u r θ s
  let coef:=fun s:ℝ=>-3*Complex.I*star (M s 1+Complex.I*M s Complex.I)
  let B:=36864*δ*ρ
  have hd:0<Scales.d q L k:=Scales.d_pos q L k
  have hτR:0<τR:=Scales.tau_pos q L k
  have hτD:0<τD:=Scales.tau_pos q L (k+1)
  have hr:0<r:=Scales.timeRatio_pos q L k
  have hr1:r≤1:=by
    exact (div_le_one (Scales.tau_pos q L k)).mpr
      (Scales.HierarchyNeutralTailClock.tau_le hq (Scales.L_pos_of_log_eight_le hL).le (Nat.le_succ k))
  have hγ:0<γ:=div_pos (Scales.Gamma_pos q L (k+1)) (Scales.Gamma_pos q L k)
  have hte:0≤te:=add_nonneg hta (mul_nonneg hτD.le hsout)
  have hteT:te≤T:=(le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  have hrEq:r=σ^2/γ:=by
    dsimp only [r,Scales.timeRatio,Scales.tau,σ,Scales.sigma,γ]
    field_simp [(Scales.Gamma_pos q L k).ne',(Scales.Gamma_pos q L (k+1)).ne',
      (Scales.d_pos q L k).ne',(Scales.d_pos q L (k+1)).ne']
  have hModel (s:ℝ) (hs:0≤s):0≤C₀ ∧ ‖actualMoment u r θ s‖≤C₀*r+4*s:=by
    rw[hrEq]
    exact actual_model_norm hsource (Scales.sigma_pos q L k) hγ θ hs
  have hC0:0≤C₀:=(hModel 0 le_rfl).1
  have hρ:0≤ρ:=div_nonneg (Scales.R_pos L (k+1)).le (Scales.R_pos L k).le
  have hρmax:ρ≤1/8:=(div_le_iff₀ (Scales.R_pos L k)).mpr (by
    simpa only[div_eq_mul_inv,mul_comm,one_mul,Nat.succ_eq_add_one] using StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k))
  have hRatioMax:6*δ*ρ≤1/2:=by nlinarith only [mul_le_mul hδmax hρmax hρ (by norm_num : (0:ℝ)≤1/64)]
  have hClock (s:ℝ):time te τD (s/r)=f s:=by
    dsimp only [time,f,r,Scales.timeRatio,τD,τR]
    field_simp [(Scales.tau_pos q L (k+1)).ne',(Scales.tau_pos q L k).ne']
  have hNative (s:ℝ) (hs:s∈Icc (0:ℝ) U):s/r∈Icc (0:ℝ) S:=
    ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr (by simpa only[mul_comm]using hs.2.trans hUS)⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) U):f s∈Icc (0:ℝ) T:=by
    rw [←hClock s]
    exact ⟨add_nonneg hte (mul_nonneg hτD.le (hNative s hs).1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNative s hs).2 hτD.le)).trans hEnd⟩
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) U):0<D s:=(hBase.2.2.2.1 s hs).1
  have hRatio (s:ℝ) (hs:s∈Icc (0:ℝ) U):‖v s‖/D s≤6*δ*ρ:=
    (hBase.2.2.2.1 s hs).2.2.2.2.2.2
  have hHalf (s:ℝ) (hs:s∈Icc (0:ℝ) U):‖v s‖≤D s/2:=by
    have hh:‖v s‖/D s≤1/2:=(hRatio s hs).trans hRatioMax
    exact (div_le_iff₀ (hD s hs)).mp hh |>.trans_eq (by ring)
  have hyEq (s:ℝ):z s-v s=y s:=by dsimp only[z,v,y];abel
  have hXNative (s:ℝ) (hs:s∈Icc (0:ℝ) U):X s∈Metric.closedBall
      (Z (time te τD (s/r))+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw[hClock s]
    exact Metric.closedBall_subset_closedBall
      (by have hh:=mul_nonneg hδ.le (Scales.R_pos L k).le;linarith) (hBase.1.2.2.2.1 s hs)
  have hPoint:=ActualCurrentImpulseDipolePaymentHelper.current_dipole_at hT hT1 hq hL hScale hδ hδmax
    hSmall hta hS hnN p (u 0) he ψ sout hsout hEnd hFull hcarrier
  have hLow (s:ℝ) (hs:s∈Icc (0:ℝ) U):Scales.R L k/2≤D s*Scales.d q L k:=by
    have hh:=hPoint.2.2 (s/r) (hNative s hs) (X s) (hXNative s hs)
    dsimp only at hh
    rw[hClock s]at hh
    exact hh.2.2.2.2.2.2.1
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) U):z s≠0 ∧ y s≠0 ∧
      H s≤B*(C₀*r+4*s):=by
    have hh:=normalized_actual_model (Scales.L_pos_of_log_eight_le hL) hsource (hD s hs) rfl
      (hHalf s hs) (hLow s hs) θ hs.1
    rw[hyEq s]at hh
    refine ⟨hh.1,hh.2.1,?_⟩
    have hs0:0≤s:=hs.1
    exact hh.2.2.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRatio s hs) (by norm_num : (0:ℝ)≤6144))
      (by positivity : 0≤C₀*r+4*s)).trans_eq (by dsimp only[B];ring))
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,hPad⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hFlowT:=hFlow.restrict hT.le hT1
  have hTagsT (i:Fin 4):Flow.ExactTransportOn T (μ (k+1) i) (μ0 (k+1) i) (e ψ).flow:=
    (hTags (k+1) i).restrict hT1
  have hMuT (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ (k+1) i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps (k+1) hnN i).2.2.2.2.2 hT1
  have hExterior:=CanonicalClusterExteriorReferenceC1.source_data hT hFlowT (hTr.restrict hT1) hΩ1 hΩTop
    (Scales.Gamma q L (k+1)) (μ (k+1)) (μ0 (k+1)) hTagsT
    (fun i=>(hProps (k+1) hnN i).1) (fun i=>(hProps (k+1) hnN i).2.1)
    (fun i=>(hProps (k+1) hnN i).2.2.2.2.1) hMuT ⟨hte,hteT⟩
  have hf:ContinuousOn f (Icc (0:ℝ) U):=by dsimp only[f,time];fun_prop
  have hbC:ContinuousOn b (Icc (0:ℝ) U):=
    ((hExterior.2.2.2.2.2.2.1.comp hf hTime).const_smul ((Scales.d q L k)⁻¹))
  have hzC:ContinuousOn z (Icc (0:ℝ) U):=
    ((hBase.1.2.2.1.const_smul ((Scales.d q L k)⁻¹)).sub hbC)
  have hyC:ContinuousOn y (Icc (0:ℝ) U):=
    ((hBase.1.2.2.1.const_smul ((Scales.d q L k)⁻¹)).sub hBase.2.2.1)
  have hMC:ContinuousOn M (Icc (0:ℝ) U):=(actual_model_continuous ha hr hsource θ).const_smul (γ^2)
  have hCoef:ContinuousOn coef (Icc (0:ℝ) U):=
    (((hMC.clm_apply continuousOn_const).add
      ((hMC.clm_apply continuousOn_const).const_mul Complex.I)).star).const_mul (-3*Complex.I)
  have hHEq (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      H s=‖(star (z s))⁻¹^4-(star (y s))⁻¹^4‖*‖coef s‖/Scales.epsilon q L k:=by
    change ‖thirdContraction (z s) (M s)-thirdContraction (y s) (M s)‖/Scales.epsilon q L k=_
    rw [thirdContraction_eq_antiLinear (hAt s hs).1,thirdContraction_eq_antiLinear (hAt s hs).2.1,
      ←antiLinear_sub,←sub_mul,norm_antiLinear,norm_mul]
  have hHC:ContinuousOn H (Icc (0:ℝ) U):=
    (((((hzC.star.inv₀ (fun s hs=>star_ne_zero.mpr (hAt s hs).1)).pow 4).sub
      ((hyC.star.inv₀ (fun s hs=>star_ne_zero.mpr (hAt s hs).2.1)).pow 4)).norm.mul hCoef.norm).div_const
      (Scales.epsilon q L k)).congr hHEq
  have hHI:Integrable H ((volume:Measure ℝ).restrict (Icc 0 U)):=hHC.integrableOn_compact isCompact_Icc
  have hWB:=hWeight (S:=U) (s0:=1) (r:=0) hU (by norm_num) (by norm_num) (by norm_num) a hA hLower
  have hHWI:Integrable (fun s=>weight a s*H s) ((volume:Measure ℝ).restrict (Icc 0 U)):=
    (hWB.1.mul hHC).integrableOn_compact isCompact_Icc
  have hPolyI:Integrable (fun s=>weight a s*(1+s)^2) ((volume:Measure ℝ).restrict (Icc 0 U)):=by
    simpa only[zero_mul,zero_add]using hWB.2.2.1
  have hPolyB:(∫s in 0..U,weight a s*(1+s)^2)≤4*W:=by
    calc
      _≤W*(1+(1:ℝ))^2:=by simpa only[zero_mul,zero_add]using hWB.2.2.2
      _=4*W:=by ring
  have hB:0≤B:=by dsimp only[B];positivity
  have hLin (s:ℝ) (hs:0≤s):C₀*r+4*s≤(C₀+4)*(1+s)^2:=by
    have hh:=mul_le_mul_of_nonneg_left hr1 hC0
    have hsq:1≤(1+s)^2:=by nlinarith[sq_nonneg s]
    have hc:=mul_le_mul_of_nonneg_left hsq hC0
    nlinarith only[hh,hc,sq_nonneg s,hs]
  have hMajor (s:ℝ) (hs:s∈Icc (0:ℝ) U):
      weight a s*H s≤(B*(C₀+4))*(weight a s*(1+s)^2):=by
    have hh:=(hAt s hs).2.2.trans (mul_le_mul_of_nonneg_left (hLin s hs.1) hB)
    have hw:0≤weight a s:=(Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hh hw).trans_eq (by ring)
  have hInt:=intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hHWI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hPolyI).const_mul (B*(C₀+4))) hMajor
  refine ⟨hC0,actual_model_continuous ha hr hsource θ,?_,hHC,hHI,hHWI,?_⟩
  · intro s hs
    exact ⟨(hAt s hs).1,(hAt s hs).2.1,(hModel s hs.1).2,(hAt s hs).2.2⟩
  · calc
      _≤∫s in 0..U,(B*(C₀+4))*(weight a s*(1+s)^2):=hInt
      _=(B*(C₀+4))*(∫s in 0..U,weight a s*(1+s)^2):=intervalIntegral.integral_const_mul _ _
      _≤(B*(C₀+4))*(4*W):=mul_le_mul_of_nonneg_left hPolyB (by positivity)
      _=147456*δ*(Scales.R L (k+1)/Scales.R L k)*W*(C₀+4):=by dsimp only[B,ρ];ring

end EulerLean.Patch.ActualReceiverModelPoleChangeHelper
