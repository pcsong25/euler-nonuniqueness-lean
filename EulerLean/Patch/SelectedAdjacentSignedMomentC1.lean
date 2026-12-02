import EulerLean.Patch.HierarchyOutgoingPairComplexMomentC1
import EulerLean.Vortex.ReceiverForcing

/-!
# Actual adjacent signed complex moment comparison

Printed43--44 and53--55: consume the SAME outgoing pair errors and genuine
ALL-four concentration output, at the original exterior origin. The actual
signed integral retains every covariance and no current impulse is set to
zero. Constants depend on fixed K/Cstar/Cpair before scales and times.
Only finite signed-moment algebra is added; field multipoles, original
stage production, upper envelopes and weighted forcing remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedAdjacentSignedMomentHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex ConfigurationField
open scoped ENNReal

private theorem product_difference (a b c d:Plane):
    ‖a*b-c*d‖≤‖a-c‖*‖b‖+‖c‖*‖b-d‖:=by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])

private theorem point_difference (y z:Configuration) (b:Plane) {K T:ℝ}
    (hD1:‖GeneralPairs.d₁ y‖≤2) (hD2:‖GeneralPairs.d₂ y‖≤2)
    (hM1:‖GeneralPairs.m₁ z‖≤3*(K+T)) (hM2:‖GeneralPairs.m₂ z‖≤3*(K+T)):
    ‖(∑i:Fin 4,strength i • (y i-b)^2)-(∑i:Fin 4,strength i • (z i)^2)‖≤
      4*(‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖)+
      6*(K+T)*(‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖):=by
  have hP1:=product_difference (GeneralPairs.m₁ y-b) (GeneralPairs.d₁ y)
    (GeneralPairs.m₁ z) (GeneralPairs.d₁ z)
  have hP2:=product_difference (GeneralPairs.m₂ y-b) (GeneralPairs.d₂ y)
    (GeneralPairs.m₂ z) (GeneralPairs.d₂ z)
  have hN1:=mul_le_mul_of_nonneg_left hD1 (norm_nonneg (GeneralPairs.m₁ y-b-GeneralPairs.m₁ z))
  have hN2:=mul_le_mul_of_nonneg_left hD2 (norm_nonneg (GeneralPairs.m₂ y-b-GeneralPairs.m₂ z))
  have hV1:=mul_le_mul_of_nonneg_right hM1 (norm_nonneg (GeneralPairs.d₁ y-GeneralPairs.d₁ z))
  have hV2:=mul_le_mul_of_nonneg_right hM2 (norm_nonneg (GeneralPairs.d₂ y-GeneralPairs.d₂ z))
  have hId:
      (∑i:Fin 4,strength i • (y i-b)^2)-(∑i:Fin 4,strength i • (z i)^2)=
      (2:ℝ) • (((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y-GeneralPairs.m₁ z*GeneralPairs.d₁ z)+
        ((GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y-GeneralPairs.m₂ z*GeneralPairs.d₂ z)):=by
    have hy:=SourceGroupedComplexMoment.point_pair_identity y 1 b
    have hz:=SourceGroupedComplexMoment.point_pair_identity z 1 0
    simp only [one_mul,mul_one,sub_zero] at hy hz
    rw [hy,hz,←smul_sub]
    congr 1
    ring
  rw [hId,norm_smul,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ))]
  have hN:=norm_add_le
    ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y-GeneralPairs.m₁ z*GeneralPairs.d₁ z)
    ((GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y-GeneralPairs.m₂ z*GeneralPairs.d₂ z)
  nlinarith only [hN,hP1,hP2,hN1,hN2,hV1,hV2]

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

theorem adjacent_moment_at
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
    let M:=∫x:Plane,ω x • (x-b)^2
    let P:=(2*Γ:ℝ) • ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+(GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y)
    let Q:=Γ • (∑i:Fin 4,strength i • (z i)^2)
    let C:=fun i=>∫x:Plane,ν i T x • (x-y i)^2
    let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
    let Em:=‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
    HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S spre μ ν ∧
    (∀i,Integrable (fun x:Plane=>ν i T x • x) volume ∧
      Integrable (fun x:Plane=>ν i T x • (x-b)^2) volume ∧
      Integrable (fun x:Plane=>ν i T x • (x-y i)^2) volume ∧
      Integrable (fun x:Plane=>ν i T x*‖x-y i‖^2) volume) ∧
    Integrable (fun x:Plane=>ω x • (x-b)^2) volume ∧
    M=P+Γ • ((C 0-C 2)+(C 1-C 3)) ∧
    ‖M-Q‖≤|Γ| * ((∑i:Fin 4,variance (ν i T))+4*Em+6*(K+T)*Ev) ∧
    ‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*(E*(1+T)+Md*(T+T^2))) ∧
    ∀r s A Cr:ℝ,0<r→s=r*T→Md≤Cr*r*A→
      r*‖M-Q‖≤|Γ| * (((6*K+10)*Cstar+2*Cpair)*(E*(r+s)+Cr*A*(r*s+s^2))):=by
  dsimp only
  let y:=fun i=>center (ν i T)
  let z:=SourceArcCenteredReference.reference qrot u T
  let M:=∫x:Plane,ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>ν i T) x • (x-b)^2
  let P:=(2*Γ:ℝ) • ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+(GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y)
  let Q:=Γ • (∑i:Fin 4,strength i • (z i)^2)
  let Ev:=‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖+‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖
  let Em:=‖GeneralPairs.m₁ y-b-GeneralPairs.m₁ z‖+‖GeneralPairs.m₂ y-b-GeneralPairs.m₂ z‖
  let F:=E*(1+T)+Md*(T+T^2)
  have hFirst (i:Fin 4):Integrable (fun x:Plane=>ν i T x • x) volume:=
    (PairVariance.integrable_centered_moments (hTop i) (hs i) 0).2.1.congr
      (Eventually.of_forall fun x=>by simp only [sub_zero])
  have hBase:=SourceGroupedComplexMoment.four_tag hTop hpos hmass hs Γ b
  have hRef:=reference_midpoints hK ha hT.1 u hu hA hV hU hC hR qrot
  have hPoint:=point_difference y z b hD1 hD2 hRef.1 hRef.2
  have hPQ:‖P-Q‖≤|Γ| * (4*Em+6*(K+T)*Ev):=by
    have hId:P-Q=Γ • ((∑i:Fin 4,strength i • (y i-b)^2)-
        (∑i:Fin 4,strength i • (z i)^2)):=by
      dsimp only [P,Q]
      rw [smul_sub]
      congr 1
      rw [←SourceGroupedComplexMoment.point_pair_identity y Γ b]
      simp only [Finset.smul_sum,smul_smul]
    rw [hId,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hPoint (abs_nonneg Γ)
  have hRaw:‖M-Q‖≤|Γ| * ((∑i:Fin 4,variance (ν i T))+4*Em+6*(K+T)*Ev):=by
    have hTri:=norm_add_le (M-P) (P-Q)
    rw [sub_add_sub_cancel] at hTri
    exact (hTri.trans (add_le_add hBase.2.2.2.1 hPQ)).trans_eq (by ring)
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
  refine ⟨hAll,fun i=>⟨hFirst i,(hBase.1 i).1,(hBase.1 i).2.1,(hBase.1 i).2.2⟩,
    hBase.2.1,hBase.2.2.1,hRaw,hNorm,?_⟩
  intro r s A Cr hr hClock hRemote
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

private theorem receiver_clock_payment {r s T E Md A Cr C:ℝ}
    (hr:0<r) (hT:0≤T) (hClock:s=r*T) (hC:0≤C) (hRemote:Md≤Cr*r*A):
    r*(1+T)=r+s ∧ r^2*(T+T^2)=r*s+s^2 ∧
    r*(C*(E*(1+T)+Md*(T+T^2)))≤C*(E*(r+s)+Cr*A*(r*s+s^2)):=by
  have hOne:r*(1+T)=r+s:=by rw [hClock];ring
  have hTwo:r^2*(T+T^2)=r*s+s^2:=by rw [hClock];ring
  refine ⟨hOne,hTwo,?_⟩
  have hh:=mul_le_mul_of_nonneg_right hRemote (by positivity:0≤T+T^2)
  calc
    _≤r*(C*(E*(1+T)+(Cr*r*A)*(T+T^2))):=by gcongr
    _=C*(E*(r+s)+Cr*A*(r*s+s^2)):=by rw [hClock];ring

private theorem hierarchy_remote_clock (q L:ℝ) (n:ℕ):
    HierarchyRemoteClockCapsC1.clockCap q L (n+1)=
      320*Scales.timeRatio q L n*(Scales.tau q L n*Scales.h L^Scales.beta q):=by
  unfold HierarchyRemoteClockCapsC1.clockCap Scales.timeRatio
  field_simp [(Scales.tau_pos q L n).ne']

theorem hierarchy_receiver_clock_payment (q L:ℝ) (n:ℕ) {s T E C:ℝ}
    (hT:0≤T) (hClock:s=Scales.timeRatio q L n*T) (hC:0≤C):
    Scales.timeRatio q L n*(1+T)=Scales.timeRatio q L n+s ∧
    (Scales.timeRatio q L n)^2*(T+T^2)=Scales.timeRatio q L n*s+s^2 ∧
    Scales.timeRatio q L n*(C*(E*(1+T)+HierarchyRemoteClockCapsC1.clockCap q L (n+1)*(T+T^2)))≤
      C*(E*(Scales.timeRatio q L n+s)+320*(Scales.tau q L n*Scales.h L^Scales.beta q)*
        (Scales.timeRatio q L n*s+s^2)):=by
  exact receiver_clock_payment (Scales.timeRatio_pos q L n) hT hClock hC
    (hierarchy_remote_clock q L n).le

end EulerLean.Patch.SelectedAdjacentSignedMomentHelper
