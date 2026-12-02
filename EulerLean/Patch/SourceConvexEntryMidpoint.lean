import EulerLean.Patch.SourceEntryRelativeMidpoint
import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Patch.SourceProbabilityCentroidBall

/-! Entry-relative signed midpoint rate with actual convex macro Taylor error. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceConvexEntryMidpoint
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField GeneralPairs
open scoped ENNReal Topology

private theorem norm_q (u : Fin 4→Plane) :
    ‖GeneralPairs.q u‖≤(‖u 0‖+‖u 1‖+‖u 2‖+‖u 3‖)/2 := by
  rw [GeneralPairs.q,m₁,m₂,←sub_div,norm_div]
  norm_num only [Complex.norm_two]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) (norm_add_le _ _))) (by norm_num)).trans_eq (by ring)

private theorem remote_q {A : ℝ} (hA : 0≤A) (b : Configuration) (V : Plane→Plane)
    (hLip : ∀i j:Fin 4,‖V (b i)-V (b j)‖≤A*‖b i-b j‖) :
    ‖GeneralPairs.q (fun i=>V (b i))‖≤
      A*(‖GeneralPairs.q b‖+(‖d₁ b‖+‖d₂ b‖)/2) := by
  have hcross (i j:Fin 4) (he : b i-b j=GeneralPairs.q b+(d₁ b-d₂ b)/2 ∨
      b i-b j=GeneralPairs.q b-(d₁ b-d₂ b)/2) :
      ‖b i-b j‖≤‖GeneralPairs.q b‖+(‖d₁ b‖+‖d₂ b‖)/2:=by
    have hh : ‖(d₁ b-d₂ b)/2‖≤(‖d₁ b‖+‖d₂ b‖)/2:=by
      simpa only [norm_div,Complex.norm_two] using div_le_div_of_nonneg_right (norm_sub_le (d₁ b) (d₂ b)) (by norm_num : (0:ℝ)≤2)
    rcases he with he|he
    · rw [he];exact (norm_add_le _ _).trans (add_le_add_right hh _)
    · rw [he];exact (norm_sub_le _ _).trans (add_le_add_right hh _)
  have h01:=hcross 0 1 (Or.inl (by unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring))
  have h23:=hcross 2 3 (Or.inr (by unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring))
  have he : GeneralPairs.q (fun i=>V (b i))=((V (b 0)-V (b 1))+(V (b 2)-V (b 3)))/2:=by
    unfold GeneralPairs.q m₁ m₂;ring
  rw [he,norm_div]
  norm_num only [Complex.norm_two]
  calc
    _≤(‖V (b 0)-V (b 1)‖+‖V (b 2)-V (b 3)‖)/2:=div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _≤(A*(‖GeneralPairs.q b‖+(‖d₁ b‖+‖d₂ b‖)/2)+A*(‖GeneralPairs.q b‖+(‖d₁ b‖+‖d₂ b‖)/2))/2:=by
      exact div_le_div_of_nonneg_right (add_le_add ((hLip 0 1).trans (mul_le_mul_of_nonneg_left h01 hA))
        ((hLip 2 3).trans (mul_le_mul_of_nonneg_left h23 hA))) (by norm_num)
    _=_:=by ring


/-- Actual support segments in the common convex macro region give the
variance-sensitive remote error. No entire doubled core ball is required. -/
theorem at_time {T : ℝ} (hT : 0<T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {Γ : ℝ} (hΓ : 0≤Γ) (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀i,MemLp (μ₀ i) 1 volume) (hTop : ∀i,MemLp (μ₀ i) ⊤ volume)
    (hc : ∀i,HasCompactSupport (μ₀ i))
    (hμ : ∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos : ∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x) (hmass : ∀i,(∫x:Plane,μ₀ i x)=1)
    {t tin r a d ell A H : ℝ} (ht : t∈Ioo (0:ℝ) T) (_htin : tin∈Icc (0:ℝ) T) (_hAfter : tin≤t) (hd : 0<d) (hr : 0<r) (ha : 0<a)
    (hra : r≤a/8)
    (hs : ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (hsep : ∀i j:Fin 4,j≠i→a≤‖centroid (μ i) t-centroid (μ j) t‖)
    (hfar : 4*d≤ell) (hQ : ell≤‖GeneralPairs.q (fun i=>centroid (μ i) t)‖)
    (hPair : ‖d₁ (fun i=>centroid (μ i) t)‖≤2*d ∧ ‖d₂ (fun i=>centroid (μ i) t)‖≤2*d)
    (hEntry : a≤‖d₁ (fun i=>centroid (μ i) tin)‖ ∧ a≤‖d₂ (fun i=>centroid (μ i) tin)‖)
    {S : Set Plane} (hS : Convex ℝ S)
    {Z : Plane} {R : ℝ} (hR : 0≤R)
    (hMacro : ∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall Z R→μ i t x=0)
    (hSub : Metric.closedBall Z R⊆S)
    (hC : ∀x∈S,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x)
    (hA : ∀x∈S,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x‖≤A)
    (hH : ∀x∈S,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t)) x‖≤H) :
    let b:=fun s i=>centroid (μ i) s
    let y:=fun s=>GeneralPairs.q (b s)
    let w0:=-kernel (d⁻¹ • d₁ (b tin))+kernel (d⁻¹ • d₂ (b tin))
    HasDerivAt y (deriv y t) t ∧
    ‖deriv y t-(Γ/d) • w0‖≤
      (Γ/a^2)*(‖d₁ (b t)-d₁ (b tin)‖+‖d₂ (b t)-d₂ (b tin)‖)+32*Γ*d/ell^2+
      (2048*Γ/a^3+H/2)*(∑i:Fin 4,CorrectedEnergyStatic.variance (μ i t))+
      A*(‖y t‖+(‖d₁ (b t)‖+‖d₂ (b t)‖)/2) := by
  let b:=fun s i=>centroid (μ i) s
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s))
  let u:=fun i:Fin 4=>deriv (centroid (μ i)) t
  let v:=fun i:Fin 4=>CorrectedEnergyStatic.variance (μ i t)
  let e:=fun i:Fin 4=>u i-(Γ • field (b t) i+V t (b t i))
  let M:=(1024*Γ/a^3)*(∑i,v i)
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ
  have hb (i:Fin 4):HasDerivAt (centroid (μ i)) (u i) t:=
    ((hDyn.2.2 t ht).1 i).differentiableAt.hasDerivAt
  have hy : HasDerivAt (fun s=>GeneralPairs.q (b s)) (GeneralPairs.q u) t:=by
    exact (((hb 0).add (hb 2)).div_const (2:Plane)).sub (((hb 1).add (hb 3)).div_const (2:Plane))
  have hp (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties hT hflow (htr i)
    (h1 i) (hTop i) (hpos i) (hmass i) (Ioo_subset_Icc_self ht)
  have hCenter (i:Fin 4):b t i∈S:=hSub
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hp i).1 (hp i).2.1
      (hp i).2.2.1 (hp i).2.2.2 hR (hMacro i)).2.2
  have hInternal (i:Fin 4):‖ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i‖≤M:=by
    have hI:=CentroidAveragingError.internal_centroid_error strength (fun j=>μ j t) i
      (fun j=>by fin_cases j <;> norm_num [strength])
      (fun j=>(hp j).1) (fun j=>(hp j).2.1) (fun j=>(hp j).2.2.1) (fun j=>(hp j).2.2.2)
      hr ha hra hs (hsep i)
    have he : (∫x:Plane,μ i t x • CentroidAveragingError.internalField strength (fun j=>μ j t) i x)-
        CentroidAveragingError.pointField strength (fun j=>μ j t) i=
          ClusterImpulse.internalError strength (fun j=>μ j t) i:=by
      rw [hI.2.1]
      simp only [ClusterImpulse.internalError,CentroidAveragingError.pointField,smul_sub,Finset.sum_sub_distrib]
    have hNorm:‖ClusterImpulse.internalError strength (fun j=>μ j t) i‖≤
        (1024/a^3)*∑j:Fin 4,CorrectedEnergyStatic.variance (μ j t):=by
      rw [←he]
      simpa only [Fintype.card_fin,Nat.cast_ofNat,CorrectedEnergyStatic.variance,
        CorrectedEnergyStatic.center,show (256:ℝ)*4=1024 by norm_num] using! hI.2.2.2
    have hscale:ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i=
        Γ • ClusterImpulse.internalError strength (fun j=>μ j t) i:=by
      simp only [ClusterImpulse.internalError,CentroidAveragingError.pointField,smul_sub,Finset.smul_sum,smul_smul]
    rw [hscale,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left hNorm hΓ).trans_eq (by dsimp only [M,v];ring)
  have hExt (i:Fin 4):‖(∫x:Plane,μ i t x • V t x)-V t (b t i)‖≤H*v i:=by
    have hh:=NeutralClusterVelocityTaylor.average_remainder_bound hS hC hH (hp i).2.1
      (hp i).2.2.1 (hp i).2.2.2 (hMacro i) hSub (hCenter i)
    simpa only [b,V,v,CorrectedEnergyStatic.center,TransportMoment.centroid,sub_self,map_zero,
      sub_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using hh.2.2.2.2
  have he (i:Fin 4):‖e i‖≤M+H*v i:=by
    have hj:=((hDyn.2.2 t ht).1 i).deriv
    change u i=Γ • field (b t) i+(ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i+
      ∫x:Plane,μ i t x • V t x) at hj
    have heq:e i=ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i+
        ((∫x:Plane,μ i t x • V t x)-V t (b t i)):=by dsimp only [e];rw [hj,add_sub_add_left_eq_sub,add_sub_assoc]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hInternal i) (hExt i))
  have heQ : ‖GeneralPairs.q e‖≤2*M+(H/2)*(∑i,v i):=by
    have hh:=norm_q e
    simp only [Fin.sum_univ_four] at *
    linarith only [hh,he 0,he 1,he 2,he 3]
  have hIn (i:Fin 4):b t i∈S:=hCenter i
  have hA0 : 0≤A:=(norm_nonneg _).trans (hA _ (hIn 0))
  have hL (i j:Fin 4):‖V t (b t i)-V t (b t j)‖≤A*‖b t i-b t j‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun x hx=>(hC x hx).differentiableAt (by norm_num))
      hA (hIn j) (hIn i)
  have hRemote:=remote_q hA0 (b t) (V t) hL
  have hQE : GeneralPairs.q u-Γ • GeneralPairs.q (field (b t))=
      GeneralPairs.q e+GeneralPairs.q (fun i=>V t (b t i)):=by
    dsimp only [GeneralPairs.q,m₁,m₂,e]
    simp only [Complex.real_smul]
    ring
  have hResidual : ‖GeneralPairs.q u-Γ • GeneralPairs.q (field (b t))‖≤
      2*M+(H/2)*(∑i,v i)+A*(‖GeneralPairs.q (b t)‖+(‖d₁ (b t)‖+‖d₂ (b t)‖)/2):=by
    rw [hQE]
    exact (norm_add_le _ _).trans (add_le_add heQ hRemote)
  have hRate1:=SourceEntryRelativeMidpoint.point_rates hd hfar hQ hPair.1 hPair.2
  have hRate2:=SourceEntryRelativeMidpoint.point_rates (Q:=-GeneralPairs.q (b t)) hd hfar (by simpa only [norm_neg] using hQ) hPair.2 hPair.1
  have hPoint : ‖Γ • GeneralPairs.q (field (b t))-Γ • (-kernel (d₁ (b t))+kernel (d₂ (b t)))‖≤32*Γ*d/ell^2:=by
    rw [←smul_sub]
    have hh : GeneralPairs.q (field (b t))-(-kernel (d₁ (b t))+kernel (d₂ (b t)))=
        midpointCorrection (GeneralPairs.q (b t)) (d₁ (b t)) (d₂ (b t))-
        midpointCorrection (-GeneralPairs.q (b t)) (d₂ (b t)) (d₁ (b t)):=by rw [q_field,add_sub_assoc,add_sub_cancel_left]
    rw [hh,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hRate1.2 hRate2.2)) hΓ).trans_eq (by ring)
  have hk1:=norm_kernel_sub_le ha (hsep 0 2 (by decide)) hEntry.1
  have hk2:=norm_kernel_sub_le ha (hsep 1 3 (by decide)) hEntry.2
  change ‖kernel (d₁ (b t))-kernel (d₁ (b tin))‖≤‖d₁ (b t)-d₁ (b tin)‖/a^2 at hk1
  change ‖kernel (d₂ (b t))-kernel (d₂ (b tin))‖≤‖d₂ (b t)-d₂ (b tin)‖/a^2 at hk2
  have hKernel : ‖Γ • (-kernel (d₁ (b t))+kernel (d₂ (b t)))-
      Γ • (-kernel (d₁ (b tin))+kernel (d₂ (b tin)))‖≤
      (Γ/a^2)*(‖d₁ (b t)-d₁ (b tin)‖+‖d₂ (b t)-d₂ (b tin)‖):=by
    rw [←smul_sub]
    have heq : (-kernel (d₁ (b t))+kernel (d₂ (b t)))-(-kernel (d₁ (b tin))+kernel (d₂ (b tin)))=
        -(kernel (d₁ (b t))-kernel (d₁ (b tin)))+(kernel (d₂ (b t))-kernel (d₂ (b tin))):=by ring
    rw [heq,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by simpa only [norm_neg] using add_le_add hk1 hk2)) hΓ).trans_eq (by ring)
  have hw : (Γ/d) • (-kernel (d⁻¹ • d₁ (b tin))+kernel (d⁻¹ • d₂ (b tin)))=
      Γ • (-kernel (d₁ (b tin))+kernel (d₂ (b tin))):=by
    have hscale (z:Plane):kernel (d⁻¹ • z)=d • kernel z:=by
      simpa only [Complex.real_smul,inv_inv] using kernel_real_dilation d⁻¹ z
    rw [hscale,hscale,←smul_neg,←smul_add,smul_smul,div_mul_cancel₀ _ hd.ne']
  refine ⟨hy.differentiableAt.hasDerivAt,?_⟩
  rw [hy.deriv,hw]
  have hh:=norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.q u)
    (Γ • GeneralPairs.q (field (b t))) (Γ • (-kernel (d₁ (b tin))+kernel (d₂ (b tin))))
  have hh2:=norm_sub_le_norm_sub_add_norm_sub (Γ • GeneralPairs.q (field (b t)))
    (Γ • (-kernel (d₁ (b t))+kernel (d₂ (b t)))) (Γ • (-kernel (d₁ (b tin))+kernel (d₂ (b tin))))
  dsimp only [M,v] at hResidual
  have hTotal:=hh.trans (add_le_add hResidual (hh2.trans (add_le_add hPoint hKernel)))
  convert! hTotal using 1; ring

end EulerLean.Patch.SourceConvexEntryMidpoint
