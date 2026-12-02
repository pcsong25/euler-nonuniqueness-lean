import EulerLean.Patch.SelectedAdjacentSignedMomentC1
import EulerLean.Patch.ComplexMomentTensor

/-!
# Actual adjacent full tensor moment

Printed43--44,(5.8). Genuine original-density tensor covariances retain
ALL four terms, the original exterior origin and possible current impulse.
The actual operator norm, not its complex trace-free projection, is used.
No selected factory, original-stage producer or field multipole is added.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedAdjacentTensorMomentHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex ConfigurationField SignedMoment
open scoped ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace

private theorem tensor_integrable {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    {c:Plane} {R:ℝ} (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall c R→μ x=0)
    (a b:Plane):Integrable (fun x:Plane=>μ x • tensor (x-a) (x-b)) volume:=by
  apply CenteredDensityEstimate.integrable_weighted hTop hs
  unfold tensor
  exact (((InnerProductSpace.rankOne ℝ).continuous.comp (continuous_id.sub continuous_const)).clm_apply
    (continuous_id.sub continuous_const)).continuousOn

private theorem component_covariance {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐx∂(volume:Measure Plane),0≤μ x) (hmass:(∫x:Plane,μ x)=1)
    {c:Plane} {R:ℝ} (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall c R→μ x=0) (b:Plane):
    let y:=center μ
    Integrable (fun x:Plane=>μ x • x) volume ∧
    Integrable (fun x:Plane=>μ x • tensor (x-b) (x-b)) volume ∧
    Integrable (fun x:Plane=>μ x • tensor (x-y) (x-y)) volume ∧
    Integrable (fun x:Plane=>μ x*‖x-y‖^2) volume ∧
    (∫x:Plane,μ x • tensor (x-b) (x-b))=
      tensor (y-b) (y-b)+(∫x:Plane,μ x • tensor (x-y) (x-y)) ∧
    ‖∫x:Plane,μ x • tensor (x-y) (x-y)‖≤variance μ:=by
  dsimp only
  let y:=center μ
  let a:=y-b
  have hFirst:Integrable (fun x:Plane=>μ x • x) volume:=
    (PairVariance.integrable_centered_moments hTop hs 0).2.1.congr
      (Eventually.of_forall fun x=>by simp only [sub_zero])
  obtain ⟨hμ,hV,hVar⟩:=PairVariance.integrable_centered_moments hTop hs y
  have hz:(∫x:Plane,μ x • (x-y))=0:=by
    simpa only [y,CorrectedEnergyStatic.center] using CenteredDensityEstimate.first_moment_centroid hTop hs hmass
  have hB:=tensor_integrable hTop hs b b
  have hC:=tensor_integrable hTop hs y y
  let LL:Plane→L[ℝ](Plane→L[ℝ]Plane):=(InnerProductSpace.rankOne ℝ).flip a
  let LR:Plane→L[ℝ](Plane→L[ℝ]Plane):=(InnerProductSpace.rankOne ℝ) a
  have hLI:Integrable (fun x:Plane=>μ x • tensor (x-y) a) volume:=by
    simpa only [LL,map_smul,tensor,ContinuousLinearMap.flip_apply] using LL.integrable_comp hV
  have hRI:Integrable (fun x:Plane=>μ x • tensor a (x-y)) volume:=by
    simpa only [LR,map_smul,tensor] using LR.integrable_comp hV
  have hL:(∫x:Plane,μ x • tensor (x-y) a)=0:=by
    have hh:=LL.integral_comp_comm hV
    rw [hz,map_zero] at hh
    simpa only [LL,map_smul,tensor,ContinuousLinearMap.flip_apply] using hh
  have hRight:(∫x:Plane,μ x • tensor a (x-y))=0:=by
    have hh:=LR.integral_comp_comm hV
    rw [hz,map_zero] at hh
    simpa only [LR,map_smul,tensor] using hh
  have hK:Integrable (fun x:Plane=>μ x • tensor a a) volume:=hμ.smul_const _
  have hEq:(∫x:Plane,μ x • tensor (x-b) (x-b))=
      tensor a a+(∫x:Plane,μ x • tensor (x-y) (x-y)):=by
    calc
      _=∫x:Plane,((μ x • tensor (x-y) (x-y)+μ x • tensor (x-y) a)+
          μ x • tensor a (x-y))+μ x • tensor a a:=by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [show x-b=(x-y)+a by dsimp only [a];ring,
          tensor_add_left,tensor_add_right,tensor_add_right]
        simp only [smul_add]
        exact (add_assoc _ _ _).symm
      _=(∫x:Plane,μ x • tensor (x-y) (x-y))+0+0+(1:ℝ) • tensor a a:=by
        have hAdd1:=integral_add hC hLI
        have hAdd2:=integral_add (hC.add hLI) hRI
        have hAdd3:=integral_add ((hC.add hLI).add hRI) hK
        simp only [Pi.add_apply] at hAdd1 hAdd2 hAdd3
        rw [hAdd3,hAdd2,hAdd1,hL,hRight,integral_smul_const,hmass]
      _=_:=by simp only [add_zero,one_smul];exact add_comm _ _
  refine ⟨hFirst,hB,hC,hVar,hEq,?_⟩
  apply norm_integral_le_of_norm_le hVar
  filter_upwards [hpos] with x hx
  rw [norm_smul,Real.norm_of_nonneg hx,norm_tensor,pow_two]

private theorem point_pair_tensor (y:Configuration) (Γ:ℝ) (b:Plane):
    (∑i:Fin 4,(Γ*strength i) • tensor (y i-b) (y i-b))=
      Γ • (tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
        tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
        tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
        tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b)):=by
  rw [circulation_weighted_moment,secondMoment_eq]
  have hm1:GeneralPairs.m₁ y-b=(1/2:ℝ) • ((y 0-b)+(y 2-b)):=by
    simp only [GeneralPairs.m₁,Complex.real_smul];push_cast;ring
  have hm2:GeneralPairs.m₂ y-b=(1/2:ℝ) • ((y 1-b)+(y 3-b)):=by
    simp only [GeneralPairs.m₂,Complex.real_smul];push_cast;ring
  have hd1:GeneralPairs.d₁ y=(y 0-b)-(y 2-b):=by dsimp only [GeneralPairs.d₁];ring
  have hd2:GeneralPairs.d₂ y=(y 1-b)-(y 3-b):=by dsimp only [GeneralPairs.d₂];ring
  rw [hm1,hm2,hd1,hd2]
  simp only [tensor_smul_left,tensor_smul_right,tensor_add_left,tensor_add_right,
    tensor_sub_left,tensor_sub_right]
  module

private theorem covariance_pair (C:Fin 4→Plane→L[ℝ]Plane) (Γ:ℝ):
    (∑i:Fin 4,(Γ*strength i) • C i)=Γ • ((C 0-C 2)+(C 1-C 3)):=by
  simp only [Fin.sum_univ_four,show strength (0:Fin 4)=(1:ℝ) from rfl,
    show strength (1:Fin 4)=(1:ℝ) from rfl,show strength (2:Fin 4)=(-1:ℝ) from rfl,
    show strength (3:Fin 4)=(-1:ℝ) from rfl]
  module

private theorem four_tag_tensor {μ:Fin 4→Plane→ℝ} (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i x) (hmass:∀i,(∫x:Plane,μ i x)=1)
    {c:Plane} {R:ℝ} (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall c R→μ i x=0)
    (Γ:ℝ) (b:Plane):
    let y:=fun i=>center (μ i)
    let C:=fun i=>∫x:Plane,μ i x • tensor (x-y i) (x-y i)
    let P:=Γ • (tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
      tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
      tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
      tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b))
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    let M:=∫x:Plane,ω x • tensor (x-b) (x-b)
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun x:Plane=>μ i x • tensor (x-b) (x-b)) volume ∧
      Integrable (fun x:Plane=>μ i x • tensor (x-y i) (x-y i)) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-y i‖^2) volume ∧ ‖C i‖≤variance (μ i)) ∧
    Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b)) volume ∧
    M=P+Γ • ((C 0-C 2)+(C 1-C 3)) ∧
    ‖M-P‖≤|Γ| * (∑i:Fin 4,variance (μ i)):=by
  dsimp only
  let y:=fun i=>center (μ i)
  let C:=fun i=>∫x:Plane,μ i x • tensor (x-y i) (x-y i)
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  let P:=Γ • (tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
    tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
    tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
    tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b))
  let M:=∫x:Plane,ω x • tensor (x-b) (x-b)
  have hData (i:Fin 4):=component_covariance (hTop i) (hpos i) (hmass i) (hs i) b
  have hRows (i:Fin 4):Integrable (fun x:Plane=>w i • (μ i x • tensor (x-b) (x-b))) volume:=
    (hData i).2.1.smul (w i)
  have hPoint (x:Plane):ω x • tensor (x-b) (x-b)=
      ∑i:Fin 4,w i • (μ i x • tensor (x-b) (x-b)):=by
    simp only [ω,ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
  have hWhole:Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b)) volume:=
    (integrable_finsetSum Finset.univ (fun i _=>hRows i)).congr
      (Eventually.of_forall fun x=>(hPoint x).symm)
  have hEq:M=P+(∑i:Fin 4,w i • C i):=by
    calc
      _=∑i:Fin 4,w i • (∫x:Plane,μ i x • tensor (x-b) (x-b)):=by
        dsimp only [M]
        simp_rw [hPoint]
        rw [integral_finsetSum Finset.univ (fun i _=>hRows i)]
        simp only [integral_smul]
      _=(∑i:Fin 4,w i • tensor (y i-b) (y i-b))+(∑i:Fin 4,w i • C i):=by
        simp_rw [(hData _).2.2.2.2.1,smul_add]
        exact Finset.sum_add_distrib
      _=_:=by rw [point_pair_tensor]
  have hErr:‖M-P‖≤|Γ| * (∑i:Fin 4,variance (μ i)):=by
    rw [hEq,add_sub_cancel_left]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑i:Fin 4,|Γ| * variance (μ i):=by
        apply Finset.sum_le_sum
        intro i _
        have hAbs:|strength i|=1:=by fin_cases i <;>norm_num [strength]
        rw [norm_smul,Real.norm_eq_abs,show |w i|=|Γ| by simp only [w,abs_mul,hAbs,mul_one]]
        exact mul_le_mul_of_nonneg_left (hData i).2.2.2.2.2 (abs_nonneg Γ)
      _=_:=(Finset.mul_sum _ _ _).symm
  refine ⟨fun i=>⟨(hData i).1,(hData i).2.1,(hData i).2.2.1,(hData i).2.2.2.1,
      (hData i).2.2.2.2.2⟩,hWhole,?_,hErr⟩
  change M=P+Γ • ((C 0-C 2)+(C 1-C 3))
  rw [hEq,covariance_pair]

private theorem symmetric_pair_difference (a d c e:Plane):
    ‖(tensor a d+tensor d a)-(tensor c e+tensor e c)‖≤
      2*(‖a-c‖*‖d‖+‖c‖*‖d-e‖):=by
  have h1:=norm_tensor_sub_le a d c e
  have h2:‖tensor d a-tensor e c‖≤‖a-c‖*‖d‖+‖c‖*‖d-e‖:=by
    calc
      _=‖tensor e c-tensor d a‖:=norm_sub_rev _ _
      _≤‖e-d‖*‖c‖+‖d‖*‖c-a‖:=norm_tensor_sub_le e c d a
      _=_:=by rw [norm_sub_rev e d,norm_sub_rev c a];ring
  have hEq:(tensor a d+tensor d a)-(tensor c e+tensor e c)=
      (tensor a d-tensor c e)+(tensor d a-tensor e c):=by module
  rw [hEq]
  have hTri:=norm_add_le (tensor a d-tensor c e) (tensor d a-tensor e c)
  nlinarith only [h1,h2,hTri]

private theorem point_tensor_difference (y z:Configuration) (b:Plane) {K T:ℝ}
    (hD1:‖GeneralPairs.d₁ y‖≤2) (hD2:‖GeneralPairs.d₂ y‖≤2)
    (hM1:‖GeneralPairs.m₁ z‖≤3*(K+T)) (hM2:‖GeneralPairs.m₂ z‖≤3*(K+T)):
    ‖secondMoment (fun i=>y i-b)-secondMoment z‖≤
      4*(‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖)+
      6*(K+T)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖):=by
  have hy:=point_pair_tensor y 1 b
  have hz:=point_pair_tensor z 1 0
  rw [circulation_weighted_moment] at hy hz
  simp only [one_smul,sub_zero] at hy hz
  let A1:=tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)
  let A2:=tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b)
  let B1:=tensor (GeneralPairs.m₁ z) (GeneralPairs.d₁ z)+tensor (GeneralPairs.d₁ z) (GeneralPairs.m₁ z)
  let B2:=tensor (GeneralPairs.m₂ z) (GeneralPairs.d₂ z)+tensor (GeneralPairs.d₂ z) (GeneralPairs.m₂ z)
  have hEq:secondMoment (fun i=>y i-b)-secondMoment z=(A1-B1)+(A2-B2):=by
    rw [hy,hz]
    dsimp only [A1,A2,B1,B2]
    module
  have h1:=symmetric_pair_difference (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)
    (GeneralPairs.m₁ z) (GeneralPairs.d₁ z)
  have h2:=symmetric_pair_difference (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)
    (GeneralPairs.m₂ z) (GeneralPairs.d₂ z)
  have hN1:=mul_le_mul_of_nonneg_left hD1 (norm_nonneg (GeneralPairs.m₁ y-b-GeneralPairs.m₁ z))
  have hN2:=mul_le_mul_of_nonneg_left hD2 (norm_nonneg (GeneralPairs.m₂ y-b-GeneralPairs.m₂ z))
  have hV1:=mul_le_mul_of_nonneg_right hM1 (norm_nonneg (GeneralPairs.d₁ y-GeneralPairs.d₁ z))
  have hV2:=mul_le_mul_of_nonneg_right hM2 (norm_nonneg (GeneralPairs.d₂ y-GeneralPairs.d₂ z))
  rw [hEq]
  have hTri:=norm_add_le (A1-B1) (A2-B2)
  dsimp only [A1,A2,B1,B2] at hTri
  nlinarith only [h1,h2,hN1,hN2,hV1,hV2,hTri]

private theorem reference_midpoints {K a T:ℝ} (hK:16≤K) (ha:a<0) (hT:0≤T)
    (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (qrot:Circle):
    let z:=SourceArcCenteredReference.reference qrot u T
    ‖GeneralPairs.m₁ z‖≤3*(K+T) ∧ ‖GeneralPairs.m₂ z‖≤3*(K+T):=by
  have ht:T∈Ioi a:=ha.trans_le hT
  have hp:=proposition22_central_pairs (hu T ht).2 (hu T ht).1
  have he:=OutgoingAsymptotics.time_estimates ha hK (fun t ht=>(hu t ht).2)
    (fun t ht=>(hu t ht).1) hA hV hU hC hR T hT
  have hM1:GeneralPairs.m₁ (SourceArcCenteredReference.reference qrot u T)=
      rotation qrot (OutgoingAsymptotics.midpoint u T):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.1
  have hM2:GeneralPairs.m₂ (SourceArcCenteredReference.reference qrot u T)=
      rotation qrot (-OutgoingAsymptotics.midpoint u T):=by
    change (rotation qrot _+rotation qrot _)/2=_
    rw [←map_add]
    change (qrot:ℂ)*(_+_)/2=(qrot:ℂ)*_
    rw [mul_div_assoc]
    exact congrArg (fun z:Plane=>(qrot:ℂ)*z) hp.2.2.2.2.2
  constructor
  · simpa only [hM1,LinearIsometryEquiv.norm_map] using he.2.2.2.1
  · simpa only [hM2,LinearIsometryEquiv.norm_map,norm_neg] using he.2.2.2.1

theorem adjacent_tensor_at
    {ν μ:Fin 4→ℝ→Plane→ℝ} {d τ tin Rpair Cpair η S spre K Cstar E Md T a:ℝ}
    (hAll:HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S spre μ ν)
    (hT:T∈Icc (0:ℝ) S) (hK:16≤K) (hCstar:1≤Cstar) (hCpair:0≤Cpair)
    (hMd:0≤Md) (hEta:η^2≤E)
    (hTop:∀i,MemLp (ν i T) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤ν i T x)
    (hmass:∀i,(∫x:Plane,ν i T x)=1)
    {c:Plane} {R:ℝ} (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall c R→ν i T x=0)
    (b:Plane) (Γ:ℝ) (u:ℝ→VortexState) (ha:a<0)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (qrot:Circle)
    (hD1:‖GeneralPairs.d₁ (fun i=>center (ν i T))‖≤2)
    (hD2:‖GeneralPairs.d₂ (fun i=>center (ν i T))‖≤2)
    (hEv:‖GeneralPairs.d₁ (fun i=>center (ν i T))-GeneralPairs.d₁ (SourceArcCenteredReference.reference qrot u T)‖+
      ‖GeneralPairs.d₂ (fun i=>center (ν i T))-GeneralPairs.d₂ (SourceArcCenteredReference.reference qrot u T)‖≤Cstar*(E+Md*T))
    (hEm:‖GeneralPairs.m₁ (fun i=>center (ν i T))-b-GeneralPairs.m₁ (SourceArcCenteredReference.reference qrot u T)‖+
      ‖GeneralPairs.m₂ (fun i=>center (ν i T))-b-GeneralPairs.m₂ (SourceArcCenteredReference.reference qrot u T)‖≤
      Cstar*(E*(1+T)+Md*(T+T^2))):
    let y:=fun i=>center (ν i T)
    let z:=SourceArcCenteredReference.reference qrot u T
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>ν i T)
    let M:=∫x:Plane,ω x • tensor (x-b) (x-b)
    let P:=Γ • (tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
      tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
      tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
      tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b))
    let Q:=Γ • secondMoment z
    let C:=fun i=>∫x:Plane,ν i T x • tensor (x-y i) (x-y i)
    let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
    let Em:=‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
    HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S spre μ ν ∧
    (∀i,Integrable (fun x:Plane=>ν i T x • x) volume ∧
      Integrable (fun x:Plane=>ν i T x • tensor (x-b) (x-b)) volume ∧
      Integrable (fun x:Plane=>ν i T x • tensor (x-y i) (x-y i)) volume ∧
      Integrable (fun x:Plane=>ν i T x*‖x-y i‖^2) volume ∧ ‖C i‖≤variance (ν i T)) ∧
    Integrable (fun x:Plane=>ω x • tensor (x-b) (x-b)) volume ∧
    M=P+Γ • ((C 0-C 2)+(C 1-C 3)) ∧
    ‖M-Q‖≤|Γ| * ((∑i:Fin 4,variance (ν i T))+4*Em+6*(K+T)*Ev) ∧
    ‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*(E*(1+T)+Md*(T+T^2))) ∧
    (∀r s A Cr:ℝ,0<r→s=r*T→Md≤Cr*r*A→
      r*‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*(E*(r+s)+Cr*A*(r*s+s^2)))) ∧
    ∀(q L:ℝ) (n:ℕ),Md=HierarchyRemoteClockCapsC1.clockCap q L (n+1)→
      ∀s:ℝ,s=Scales.timeRatio q L n*T→
      Scales.timeRatio q L n*‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*
        (E*(Scales.timeRatio q L n+s)+320*(Scales.tau q L n*Scales.h L^Scales.beta q)*
          (Scales.timeRatio q L n*s+s^2))):=by
  dsimp only
  let y:=fun i=>center (ν i T)
  let z:=SourceArcCenteredReference.reference qrot u T
  let M:=∫x:Plane,ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>ν i T) x • tensor (x-b) (x-b)
  let P:=Γ • (tensor (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)+
      tensor (GeneralPairs.d₁ y) (GeneralPairs.m₁ y-b)+
      tensor (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)+
      tensor (GeneralPairs.d₂ y) (GeneralPairs.m₂ y-b))
  let Q:=Γ • secondMoment z
  let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
  let Em:=‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
  let F:=E*(1+T)+Md*(T+T^2)
  have hBase:=four_tag_tensor hTop hpos hmass hs Γ b
  have hRef:=reference_midpoints hK ha hT.1 u hu hA hV hU hC hR qrot
  have hPoint:=point_tensor_difference y z b hD1 hD2 hRef.1 hRef.2
  have hPQ:‖P-Q‖≤|Γ| * (4*Em+6*(K+T)*Ev):=by
    have hPair:=point_pair_tensor y Γ b
    rw [circulation_weighted_moment] at hPair
    have hId:P-Q=Γ • (secondMoment (fun i=>y i-b)-secondMoment z):=by
      dsimp only [Q]
      rw [smul_sub]
      congr 1
      exact hPair.symm
    rw [hId,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hPoint (abs_nonneg Γ)
  have hRaw:‖M-Q‖≤|Γ| * ((∑i:Fin 4,variance (ν i T))+4*Em+6*(K+T)*Ev):=by
    have hTri:=norm_add_le (M-P) (P-Q)
    rw [sub_add_sub_cancel] at hTri
    exact (hTri.trans (add_le_add hBase.2.2.2 hPQ)).trans_eq (by ring)
  have hE:0≤E:=(sq_nonneg η).trans hEta
  have ht:0≤T:=hT.1
  have hK0:0≤K:=(by norm_num:0≤(16:ℝ)).trans hK
  have hCs0:0≤Cstar:=zero_le_one.trans hCstar
  have hEF:E≤F:=by
    dsimp only [F]
    have h1:=mul_nonneg hE hT.1
    have h2:=mul_nonneg hMd (add_nonneg hT.1 (sq_nonneg T))
    nlinarith only [h1,h2]
  have hMVar:(∑i:Fin 4,variance (ν i T))≤2*Cpair*E:=
    (hAll T hT).1.trans (mul_le_mul_of_nonneg_left hEta (by positivity))
  have hGrowth:4*Em+6*(K+T)*Ev≤((6*K+10)*Cstar)*F:=by
    have h1:=mul_le_mul_of_nonneg_left hEm (by norm_num:0≤(4:ℝ))
    have hKT:0≤6*(K+T):=by positivity
    have h2:=mul_le_mul_of_nonneg_left hEv hKT
    have h3:0≤6*Cstar*(E+K*E*T+Md*T+K*Md*T^2):=by positivity
    dsimp only [Em,Ev,F] at *
    nlinarith only [h1,h2,h3]
  have hNorm:‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*F):=by
    apply hRaw.trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg Γ)
    have hv:=mul_le_mul_of_nonneg_left hEF (by positivity:0≤2*Cpair)
    nlinarith only [hMVar,hv,hGrowth]
  refine ⟨hAll,hBase.1,hBase.2.1,hBase.2.2.1,hRaw,hNorm,?_,?_⟩
  · intro r s A Cr hr hClock hRemote
    have hPay:=mul_le_mul_of_nonneg_right hRemote
      (add_nonneg ht (sq_nonneg T))
    calc
      r*‖M-Q‖≤r*(|Γ| * (((6*K+10)*Cstar+2*Cpair)*F)):=
        mul_le_mul_of_nonneg_left hNorm hr.le
      _≤r*(|Γ| * (((6*K+10)*Cstar+2*Cpair)*
          (E*(1+T)+(Cr*r*A)*(T+T^2)))):=by
        dsimp only [F]
        gcongr
      _=|Γ| * (((6*K+10)*Cstar+2*Cpair)*(E*(r+s)+Cr*A*(r*s+s^2))):=by
        rw [hClock]
        ring
  · intro q L n hMdClock s hClock
    have hCoef:0≤|Γ| * ((6*K+10)*Cstar+2*Cpair):=by positivity
    have hp:=SelectedAdjacentSignedMomentHelper.hierarchy_receiver_clock_payment (E:=E) q L n ht hClock hCoef
    rw [←hMdClock] at hp
    have hNormScaled:=mul_le_mul_of_nonneg_left hNorm (Scales.timeRatio_pos q L n).le
    exact hNormScaled.trans (by simpa only [F,mul_assoc] using hp.2.2)

end EulerLean.Patch.SelectedAdjacentTensorMomentHelper
