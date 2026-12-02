import EulerLean.Patch.CanonicalFourTagCentroidErrorC1
import EulerLean.Vortex.NeighborBootstrap

/-! Signed entry-relative midpoint velocity, with the actual remote field. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceEntryRelativeMidpoint
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField GeneralPairs
open scoped ENNReal Topology

/-- Physical pair and midpoint point-field rates on the same separated cone. -/
theorem point_rates {Q a b : Plane} {d ell : ℝ} (hd : 0<d) (hfar : 4*d≤ell)
    (hQ : ell≤‖Q‖) (ha : ‖a‖≤2*d) (hb : ‖b‖≤2*d) :
    ‖vectorRate Q a b‖≤128*d^2/ell^3 ∧ ‖midpointCorrection Q a b‖≤16*d/ell^2 := by
  have hell : 0<ell:=by linarith only [hd,hfar]
  have hhalf : 0<ell/2:=half_pos hell
  have hsub : ‖(a-b)/2‖≤2*d:=by
    rw [norm_div];norm_num only [Complex.norm_two]
    linarith only [norm_sub_le a b,ha,hb]
  have hadd : ‖(a+b)/2‖≤2*d:=by
    rw [norm_div];norm_num only [Complex.norm_two]
    linarith only [norm_add_le a b,ha,hb]
  have hs (v : Plane) (hv : ‖v‖≤2*d) : ell/2≤‖Q+v‖ ∧ ell/2≤‖Q-v‖:=by
    have hp:=norm_sub_le (Q+v) v
    have hm:=norm_add_le (Q-v) v
    rw [add_sub_cancel_right] at hp
    rw [sub_add_cancel] at hm
    constructor <;> linarith only [hp,hm,hQ,hv,hfar]
  have hq : ell/2≤‖Q‖:=by linarith only [hell,hQ]
  have hr:=norm_vectorRate_le hhalf hq (hs _ hsub).1 (hs _ hsub).2 (hs _ hadd).1 (hs _ hadd).2
  have hm:=norm_midpointCorrection_le hhalf (hs _ hsub).1 (hs _ hsub).2 (hs _ hadd).1 (hs _ hadd).2
  constructor
  · calc
      _≤2*((2*d)^2+(2*d)^2)/(ell/2)^3:=by
        apply hr.trans
        gcongr
      _=128*d^2/ell^3:=by field_simp;ring
  · calc
      _≤(2*d+2*d)/(ell/2)^2:=hm.trans (div_le_div_of_nonneg_right (add_le_add hsub hadd) (sq_nonneg _))
      _=16*d/ell^2:=by field_simp;ring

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


/-- Actual original-clock centroid jets imply the signed entry-relative
velocity estimate. Variance, pair drift and the remote spatial costs remain
literal; no fixed-orbit comparison or desired midpoint slope is a premise. -/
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
    (hObs : ∀i:Fin 4,Metric.closedBall (centroid (μ i) t) (2*r)⊆S)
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
  have hErr:=CanonicalFourTagCentroidErrorC1.bound_at hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hpos hmass ht hr ha hra hs hsep
    (fun i x hx=>hC x (hObs i (Metric.ball_subset_closedBall (by simpa only [Metric.mem_ball,dist_eq_norm] using hx))))
    (fun i x hx=>hH x (hObs i (Metric.ball_subset_closedBall (by simpa only [Metric.mem_ball,dist_eq_norm] using hx))))
  have he (i:Fin 4):‖e i‖≤M+H*v i:=by
    simpa only [e,u,M,v,b,V,abs_of_nonneg hΓ] using (hErr i).2
  have heQ : ‖GeneralPairs.q e‖≤2*M+(H/2)*(∑i,v i):=by
    have hh:=norm_q e
    simp only [Fin.sum_univ_four] at *
    linarith only [hh,he 0,he 1,he 2,he 3]
  have hIn (i:Fin 4):b t i∈S:=hObs i (Metric.mem_closedBall_self (by positivity))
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
  have hRate1:=point_rates hd hfar hQ hPair.1 hPair.2
  have hRate2:=point_rates (Q:=-GeneralPairs.q (b t)) hd hfar (by simpa only [norm_neg] using hQ) hPair.2 hPair.1
  have hPoint : ‖Γ • GeneralPairs.q (field (b t))-Γ • (-kernel (d₁ (b t))+kernel (d₂ (b t)))‖≤32*Γ*d/ell^2:=by
    rw [←smul_sub]
    have hh : GeneralPairs.q (field (b t))-(-kernel (d₁ (b t))+kernel (d₂ (b t)))=
        midpointCorrection (GeneralPairs.q (b t)) (d₁ (b t)) (d₂ (b t))-
        midpointCorrection (-GeneralPairs.q (b t)) (d₂ (b t)) (d₁ (b t)):=by rw [q_field];abel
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
        -(kernel (d₁ (b t))-kernel (d₁ (b tin)))+(kernel (d₂ (b t))-kernel (d₂ (b tin))):=by abel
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

end EulerLean.Patch.SourceEntryRelativeMidpoint
