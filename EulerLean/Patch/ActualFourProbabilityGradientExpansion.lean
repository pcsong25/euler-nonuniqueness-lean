import EulerLean.Patch.ProbabilityCanonicalGradientRemainder
import EulerLean.Patch.ClusterImpulse
import EulerLean.Vortex.NonzeroImpulsePairExpansion
import EulerLean.Patch.SourceGroupedComplexMoment
import EulerLean.Patch.DensityPointContractionComparison

/-! Actual four-probability snapshot multipole, source43--44.
The original canonical field, true centroid moments and generated current
impulse are derived before the nonzero-impulse pair expansion is applied.
No assigned derivative, moment/error certificate, zero impulse, origin
change, phase/family choice, stage estimate or weighted sign is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualFourProbabilityGradientExpansion
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open SignedMoment GeneralPairs KernelGradient RemoteGradient
open scoped ENNReal Topology

private theorem weighted_rows {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ:Fin 4→Plane→ℝ) (Γ:ℝ) (f:Plane→F)
    (h:∀i,Integrable (fun y:Plane=>μ i y • f y) volume):
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    Integrable (fun y:Plane=>ω y • f y) volume ∧
    (∫y:Plane,ω y • f y)=∑i:Fin 4,(Γ*strength i) • (∫y:Plane,μ i y • f y):=by
  dsimp only
  have hRow (i:Fin 4):Integrable (fun y:Plane=>(Γ*strength i) • (μ i y • f y)) volume:=
    (h i).smul (Γ*strength i)
  have he (y:Plane):ClusterEnergy.vorticity (fun i=>Γ*strength i) μ y • f y=
      ∑i:Fin 4,(Γ*strength i) • (μ i y • f y):=by
    simp only [ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
  refine ⟨(integrable_finsetSum Finset.univ (fun i _=>hRow i)).congr
    (Eventually.of_forall fun y=>(he y).symm),?_⟩
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _=>hRow i)]
  simp only [integral_smul]

private theorem signed_sum {F:Type*} [AddCommGroup F] [Module ℝ F]
    (Γ:ℝ) (z:Fin 4→F):
    (∑i:Fin 4,(Γ*strength i) • z i)=Γ • (z 0+z 1-z 2-z 3):=by
  simp [Fin.sum_univ_four,strength,smul_add,sub_eq_add_neg]

theorem at_point {μ:Fin 4→Plane→ℝ}
    (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass:∀i,(∫y:Plane,μ i y)=1)
    {r:ℝ} (hr:0<r)
    (hcarrier:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ i)) r→μ i y=0)
    (b x:Plane) (hD:0<‖x-b‖)
    (hsize:∀i,‖center (μ i)-b‖≤‖x-b‖/2) (hfar:8*r≤‖x-b‖) (Γ:ℝ):
    let c:=fun i=>center (μ i)
    let Y:=fun i=>c i-b
    let X:=x-b
    let D:=‖X‖
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let I:=∫y:Plane,ω y • y
    let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
    let Q:=thirdContraction X (Γ • secondMoment Y)
    let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
    (∀i,Integrable (μ i) volume ∧ Integrable (fun y:Plane=>μ i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-c i‖^2) volume ∧
      Integrable (fun y:Plane=>μ i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y • gradient (x-y)) volume ∧
      HasFDerivAt (canonicalVelocity (μ i)) (∫y:Plane,μ i y • gradient (x-y)) x ∧
      HasFDerivAt (fun z:Plane=>canonicalVelocity (μ i) z-kernel (z-c i))
        (fderiv ℝ (canonicalVelocity (μ i)) x-gradient (x-c i)) x ∧
      ‖fderiv ℝ (canonicalVelocity (μ i)) x-gradient (x-c i)‖≤1408*variance (μ i)/D^4) ∧
    Integrable ω volume ∧ MemLp ω ⊤ volume ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • gradient (x-y)) volume ∧
    (∫y:Plane,ω y)=0 ∧ I=(∑i:Fin 4,w i • c i) ∧ I=Γ • signedImpulse Y ∧
    (∀z:Plane,canonicalVelocity ω z=∑i:Fin 4,w i • canonicalVelocity (μ i) z) ∧
    HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x ∧
    fderiv ℝ (canonicalVelocity ω) x=∑i:Fin 4,w i • fderiv ℝ (canonicalVelocity (μ i)) x ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-(P+Q)‖≤
      |Γ| *(1408*(∑i:Fin 4,variance (μ i))/D^4+192*B/D^5):=by
  dsimp only
  let c:=fun i=>center (μ i)
  let Y:=fun i=>c i-b
  let X:=x-b
  let D:=‖X‖
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  let I:=∫y:Plane,ω y • y
  let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
  let Q:=thirdContraction X (Γ • secondMoment Y)
  let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
  have hD0:0<D:=hD
  have hGap (i:Fin 4):D/2≤‖x-c i‖:=by
    have ht:=norm_add_le (x-c i) (c i-b)
    rw [sub_add_sub_cancel] at ht
    have hs:=hsize i
    change ‖c i-b‖≤D/2 at hs
    change D≤‖x-c i‖+‖c i-b‖ at ht
    linarith
  have hEach (i:Fin 4):=ProbabilityCanonicalGradientRemainder.at_point
    (hTop i) (hpos i) (hmass i) hr (half_pos hD0)
    (by change 4*r≤D/2;change 8*r≤D at hfar;linarith) (hcarrier i) x (hGap i)
  have hErr (i:Fin 4):‖fderiv ℝ (canonicalVelocity (μ i)) x-gradient (x-c i)‖≤
      1408*variance (μ i)/D^4:=by
    have hh:=(hEach i).2.2.2.2.2.2.2
    convert hh using 1
    field_simp
    ring
  have h1 (i:Fin 4):MemLp (μ i) 1 volume:=memLp_one_iff_integrable.mpr (hEach i).1
  have hω:Integrable ω volume:=memLp_one_iff_integrable.mp (ClusterEnergy.memLp_vorticity w μ h1)
  have hωTop:MemLp ω ⊤ volume:=ClusterEnergy.memLp_vorticity w μ hTop
  have hFirst:=weighted_rows μ Γ (fun y=>y) (fun i=>(hEach i).2.1)
  have hK:=weighted_rows μ Γ (fun y=>kernel (x-y)) (fun i=>(hEach i).2.2.2.1)
  have hG:=weighted_rows μ Γ (fun y=>gradient (x-y)) (fun i=>(hEach i).2.2.2.2.1)
  have hNeutral:(∫y:Plane,ω y)=0:=by
    apply ClusterEnergy.neutral_of_unit_masses w μ h1 hmass
    simp [w,strength,Fin.sum_univ_four]
  have hIC:I=∑i:Fin 4,w i • c i:=hFirst.2
  have hI:I=Γ • signedImpulse Y:=by
    rw [hIC,signed_sum]
    congr 1
    simp only [signedImpulse_eq,Y]
    ring
  have hFields (z:Plane):canonicalVelocity ω z=∑i:Fin 4,w i • canonicalVelocity (μ i) z:=
    ClusterImpulse.canonical_vorticity w μ h1 hTop z
  have hSum:HasFDerivAt (canonicalVelocity ω)
      (∑i:Fin 4,w i • fderiv ℝ (canonicalVelocity (μ i)) x) x:=by
    rw [show canonicalVelocity ω=(fun z=>∑i:Fin 4,w i • canonicalVelocity (μ i) z) from funext hFields]
    convert! (HasFDerivAt.sum (u:=Finset.univ)
      (fun i _=>((hEach i).2.2.2.2.2.1.differentiableAt.hasFDerivAt).const_smul (w i))) using 1
  have hGEq:(∫y:Plane,ω y • gradient (x-y))=∑i:Fin 4,w i • fderiv ℝ (canonicalVelocity (μ i)) x:=by
    rw [hG.2]
    exact Finset.sum_congr rfl fun i _=>congrArg (fun J=>w i • J) (hEach i).2.2.2.2.2.1.fderiv.symm
  have hFD:HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x:=hGEq.symm ▸ hSum
  let V:=fun i=>gradient (x-c i)
  let G:=V 0+V 1-V 2-V 3
  have hApprox:‖fderiv ℝ (canonicalVelocity ω) x-Γ • G‖≤
      |Γ| *(1408*(∑i:Fin 4,variance (μ i))/D^4):=by
    have he:fderiv ℝ (canonicalVelocity ω) x-Γ • G=
        ∑i:Fin 4,w i • (fderiv ℝ (canonicalVelocity (μ i)) x-V i):=by
      rw [hSum.fderiv,show Γ • G=∑i:Fin 4,w i • V i from (signed_sum Γ V).symm]
      simp only [smul_sub,Finset.sum_sub_distrib]
    rw [he]
    calc
      _≤∑i:Fin 4,‖w i • (fderiv ℝ (canonicalVelocity (μ i)) x-V i)‖:=norm_sum_le _ _
      _≤∑i:Fin 4,|Γ| *(1408*variance (μ i)/D^4):=by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,show |w i|=|Γ| by fin_cases i <;> simp [w,strength]]
        exact mul_le_mul_of_nonneg_left (hErr i) (abs_nonneg Γ)
      _=_:=by simp only [Fin.sum_univ_four];ring
  have hExpansion:=NonzeroImpulsePairExpansionHelper.current_impulse_pair_expansion hD0 rfl Y hsize
  let P0:=antiLinear (-2*Complex.I*star (signedImpulse Y)/(star X)^3)
  let Q0:=thirdContraction X (secondMoment Y)
  have hPoint:G=fderiv ℝ kernel (X-Y 0)+fderiv ℝ kernel (X-Y 1)-
      fderiv ℝ kernel (X-Y 2)-fderiv ℝ kernel (X-Y 3):=by
    have hi (i:Fin 4):gradient (x-c i)=fderiv ℝ kernel (X-Y i):=by
      rw [fderiv_kernel (by
        change x-b-(c i-b)≠0
        rw [sub_sub_sub_cancel_right]
        exact norm_pos_iff.mp ((half_pos hD0).trans_le (hGap i)))]
      congr 1
      dsimp only [X,Y]
      ring
    dsimp only [G,V]
    rw [hi 0,hi 1,hi 2,hi 3]
  have hScale:Γ • (P0+Q0)=P+Q:=by
    rw [smul_add]
    congr 1
    · ext v
      simp only [P0,P,hI,antiLinear_apply,smul_apply,Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    · exact (thirdContraction_real_smul X Γ (secondMoment Y)).symm
  have hPointErr:‖Γ • G-(P+Q)‖≤|Γ| *(192*B/D^5):=by
    have hs:Γ • G-Γ • (P0+Q0)=Γ • (G-(P0+Q0)):=by
      ext v
      simp only [smul_apply,sub_apply,smul_sub]
    rw [←hScale,hs,norm_smul,Real.norm_eq_abs,hPoint]
    exact (mul_le_mul_of_nonneg_left hExpansion.2.1 (abs_nonneg Γ)).trans_eq (by ring)
  refine ⟨fun i=>⟨(hEach i).1,(hEach i).2.1,(hEach i).2.2.1,(hEach i).2.2.2.1,
      (hEach i).2.2.2.2.1,(hEach i).2.2.2.2.2.1,(hEach i).2.2.2.2.2.2.1,hErr i⟩,
    hω,hωTop,hFirst.1,hK.1,hG.1,hNeutral,hIC,hI,hFields,hFD,hSum.fderiv,?_⟩
  change ‖fderiv ℝ (canonicalVelocity ω) x-(P+Q)‖≤_
  calc
    _=‖(fderiv ℝ (canonicalVelocity ω) x-Γ • G)+(Γ • G-(P+Q))‖:=by
      congr 1
      ext v
      simp only [add_apply,sub_apply]
      ring
    _≤‖fderiv ℝ (canonicalVelocity ω) x-Γ • G‖+‖Γ • G-(P+Q)‖:=norm_add_le _ _
    _≤|Γ| *(1408*(∑i:Fin 4,variance (μ i))/D^4)+|Γ| *(192*B/D^5):=add_le_add hApprox hPointErr
    _=_:=by ring

/-- SAME snapshot: actual covariance identity and true density quadrupole.
The first point packet remains available unchanged; its original total
rows, genuine canonical derivative and generated impulse are retained here. -/
theorem density_at_point {μ:Fin 4→Plane→ℝ}
    (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass:∀i,(∫y:Plane,μ i y)=1)
    {r:ℝ} (hr:0<r)
    (hcarrier:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ i)) r→μ i y=0)
    (b x:Plane) (hD:0<‖x-b‖)
    (hsize:∀i,‖center (μ i)-b‖≤‖x-b‖/2) (hfar:8*r≤‖x-b‖) (Γ:ℝ):
    let c:=fun i=>center (μ i)
    let Y:=fun i=>c i-b
    let X:=x-b
    let D:=‖X‖
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    let I:=∫y:Plane,ω y • y
    let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
    let M:=∫y:Plane,ω y • (y-b)^2
    let Mp:=Γ • (∑i:Fin 4,strength i • (Y i)^2)
    let C:=fun i=>∫y:Plane,μ i y • (y-c i)^2
    let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
    (∀i,Integrable (fun y:Plane=>μ i y • (y-b)^2) volume ∧
      Integrable (fun y:Plane=>μ i y • (y-c i)^2) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-c i‖^2) volume) ∧
    Integrable ω volume ∧ MemLp ω ⊤ volume ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x ∧
    (∫y:Plane,ω y)=0 ∧ I=Γ • signedImpulse Y ∧
    Integrable (fun y:Plane=>ω y • tensor (y-b) (y-b)) volume ∧
    Integrable (fun y:Plane=>ω y • (y-b)^2) volume ∧
    (ComplexMomentTensor.tensorMoment ω b Complex.I).re=(ComplexMomentTensor.tensorMoment ω b 1).im ∧
    momentCoefficient (ComplexMomentTensor.tensorMoment ω b)=star M ∧
    M=Mp+Γ • ((C 0-C 2)+(C 1-C 3)) ∧ ‖M-Mp‖≤|Γ| *(∑i:Fin 4,variance (μ i)) ∧
    ‖thirdContraction X (ComplexMomentTensor.tensorMoment ω b)-
      thirdContraction X (Γ • secondMoment Y)‖=3*‖M-Mp‖/D^4 ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖≤
      |Γ| *(1411*(∑i:Fin 4,variance (μ i))/D^4+192*B/D^5):=by
  dsimp only
  let c:=fun i=>center (μ i)
  let Y:=fun i=>c i-b
  let X:=x-b
  let D:=‖X‖
  let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
  let I:=∫y:Plane,ω y • y
  let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
  let M:=∫y:Plane,ω y • (y-b)^2
  let Mp:=Γ • (∑i:Fin 4,strength i • (Y i)^2)
  let C:=fun i=>∫y:Plane,μ i y • (y-c i)^2
  let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
  obtain ⟨hTags,hω,hωTop,hFirst,hK,hG,hNeutral,hIC,hI,hFields,hFD,hSum,hPointErr⟩:=
    at_point hTop hpos hmass hr hcarrier b x hD hsize hfar Γ
  have hs:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b (D/2+r)→μ i y=0:=by
    intro i
    filter_upwards [hcarrier i] with y hy
    intro hout
    apply hy
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm] at hin ⊢
    calc
      ‖y-b‖=‖(y-c i)+(c i-b)‖:=by congr 1;ring
      _≤‖y-c i‖+‖c i-b‖:=norm_add_le _ _
      _≤r+D/2:=add_le_add hin (hsize i)
      _=_:=by ring
  have hs0:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall 0 (D/2+r+‖b‖)→μ i y=0:=by
    intro i
    filter_upwards [hs i] with y hy
    intro hout
    apply hy
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm] at hin ⊢
    simp only [sub_zero]
    calc
      ‖y‖=‖(y-b)+b‖:=by rw [sub_add_cancel]
      _≤‖y-b‖+‖b‖:=norm_add_le _ _
      _≤D/2+r+‖b‖:=add_le_add hin (le_refl ‖b‖)
  have hMoment:=SourceGroupedComplexMoment.four_tag hTop hpos hmass hs Γ b
  have hPoint:Mp=(2*Γ:ℝ) • ((m₁ c-b)*d₁ c+(m₂ c-b)*d₂ c):=by
    dsimp only [Mp]
    rw [Finset.smul_sum]
    simp only [smul_smul,Y]
    exact SourceGroupedComplexMoment.point_pair_identity c Γ b
  have hMEq:M=Mp+Γ • ((C 0-C 2)+(C 1-C 3)):=by
    rw [hPoint]
    exact hMoment.2.2.1
  have hMErr:‖M-Mp‖≤|Γ| *(∑i:Fin 4,variance (μ i)):=by
    rw [hPoint]
    exact hMoment.2.2.2.1
  have hData:=DensityPointContractionComparisonHelper.density_point_contraction hωTop
    (ClusterEnergy.support_vorticity (fun i=>Γ*strength i) μ hs0) b Γ Y (norm_pos_iff.mp hD)
  have hCon:‖thirdContraction X (Γ • secondMoment Y)-
      thirdContraction X (ComplexMomentTensor.tensorMoment ω b)‖≤
      |Γ| *(3*(∑i:Fin 4,variance (μ i))/D^4):=by
    rw [norm_sub_rev,hData.2.2.2.2]
    calc
      _≤3*(|Γ| *(∑i:Fin 4,variance (μ i)))/D^4:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMErr (by norm_num)) (pow_nonneg (norm_nonneg X) _)
      _=_:=by ring
  refine ⟨hMoment.1,hω,hωTop,hFirst,hK,hG,hFD,hNeutral,hI,
    hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,hMEq,hMErr,hData.2.2.2.2,?_⟩
  change ‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖≤_
  calc
    _=‖(fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (Γ • secondMoment Y)))+
        (thirdContraction X (Γ • secondMoment Y)-thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖:=by
      congr 1
      ext v
      simp only [add_apply,sub_apply]
      ring
    _≤‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (Γ • secondMoment Y))‖+
        ‖thirdContraction X (Γ • secondMoment Y)-thirdContraction X (ComplexMomentTensor.tensorMoment ω b)‖:=norm_add_le _ _
    _≤|Γ| *(1408*(∑i:Fin 4,variance (μ i))/D^4+192*B/D^5)+
        |Γ| *(3*(∑i:Fin 4,variance (μ i))/D^4):=add_le_add hPointErr hCon
    _=_:=by ring

end EulerLean.Patch.ActualFourProbabilityGradientExpansion
