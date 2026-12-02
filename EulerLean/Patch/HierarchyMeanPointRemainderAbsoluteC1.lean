import EulerLean.Patch.HierarchyCentroidAverage
import EulerLean.Patch.CorrectedEnergyStatic
import EulerLean.Patch.PointwiseClusterReplacement
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual absolute unsigned mean point remainder at one physical snapshot

Source printed49--51 permits absolute finite-patch averaging at the fine
index. Original transport first gives current probabilities and weighted
moments. The actual full-nonself observer and THREE signed donor-point
errors precede their exact unsigned mean and original-clock normalization.
The literal actual variance factor remains; no concentration, graph,
assigned jet, chart, phase or new scale is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMeanPointRemainderAbsoluteC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

theorem at_time {q L δ σ T:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hσ:0<σ) (hσ1:σ≤1) (hMargin:Scales.h L*σ/4≤δ)
    {m N:ℕ} (hmN:m≤N) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ j i x)
    (hmass:∀j≤N,∀i,(∫x:Plane,μ₀ j i x)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0)
    (hsep:∀i l:Fin 4,l≠i→σ*Scales.d q L m≤‖center (μ m i t)-center (μ m l t)‖)
    (hLocal:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ m i t)) (σ*Scales.d q L m/32)→μ m i t x=0):
    let d:=Scales.d q L m
    let τ:=Scales.tau q L m
    let ell:=σ*d
    let b:=fun i=>center (μ m i t)
    let Γ:=fun l=>Scales.Gamma q L m*ε l
    let W:=fun i=>HierarchyVelocitySplitting.nonself q L N m i ε (fun j l=>μ j l t)
    let F:=HierarchyExteriorFiniteGradient.field q L N m ε (fun j l=>μ j l t)
    let point:=fun i=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b i-b l)
    let obs:=fun i=>(∫x:Plane,μ m i t x • W i x)-W i (b i)
    let Q:=fun i l=>canonicalVelocity (fun y=>Γ l*μ m l t y) (b i)-(Γ l) • kernel (b i-b l)
    let r:=fun i=>(∫x:Plane,μ m i t x • W i x)-(F (b i)+point i)
    let Rmean:=SourceRigidResidual.mean r
    let A:=∑i:Fin 4,variance (μ m i t)
    let V:=A/(Scales.a q L m)^2
    (∀i,Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • W i x) volume ∧
      Integrable (fun x:Plane=>μ m i t x*‖x-b i‖^2) volume) ∧
    (∀i,r i=obs i+∑l∈Finset.univ.erase i,Q i l) ∧ 0≤V ∧
    ‖Rmean‖≤(HierarchyCentroidAverage.hessianConstant σ/(4*τ*d)+
      12*Scales.Gamma q L m/ell^3)*A ∧
    ∀k:ℕ,(τ/Scales.R L k)*‖Rmean‖≤
      (HierarchyCentroidAverage.hessianConstant σ/4+12/σ^3)*
        (Scales.eta q L m)^2*(d/Scales.R L k)*V :=by
  dsimp only
  classical
  let d:=Scales.d q L m
  let τ:=Scales.tau q L m
  let ell:=σ*d
  let b:=fun i=>center (μ m i t)
  let Γ:=fun l=>Scales.Gamma q L m*ε l
  let W:=fun i=>HierarchyVelocitySplitting.nonself q L N m i ε (fun j l=>μ j l t)
  let F:=HierarchyExteriorFiniteGradient.field q L N m ε (fun j l=>μ j l t)
  let point:=fun i=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b i-b l)
  let obs:=fun i=>(∫x:Plane,μ m i t x • W i x)-W i (b i)
  let Q:=fun i l=>canonicalVelocity (fun y=>Γ l*μ m l t y) (b i)-(Γ l) • kernel (b i-b l)
  let r:=fun i=>(∫x:Plane,μ m i t x • W i x)-(F (b i)+point i)
  let Rmean:=SourceRigidResidual.mean r
  let I:=fun i=>variance (μ m i t)
  let A:=∑i:Fin 4,I i
  let V:=A/(Scales.a q L m)^2
  let H:=HierarchyCentroidAverage.hessianConstant σ/(τ*d)
  let K:=16*Scales.Gamma q L m/ell^3
  have hd:0<d:=Scales.d_pos q L m
  have hell:0<ell:=mul_pos hσ hd
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hP (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ j i t x)=1:=
    (hP j hj i).2.2.trans (hmass j hj i)
  have hCenter (i:Fin 4):=SourceProbabilityCentroidBall.centroid_mem_closedBall
    (hNow1 m hmN i) (hNowTop m hmN i) (hP m hmN i).2.1 (hMass m hmN i)
    (mul_nonneg hδ (Scales.R_pos L m).le) (hcarrier m hmN i)
  have hObserver (i:Fin 4):=HierarchyCentroidAverage.point_error hq hL hScale hδ hδmax
    hσ hσ1 hMargin hmN ε hε (fun j l=>μ j l t) i Z
    (fun j hj l=>memLp_one_iff_integrable.mp (hNow1 j hj l)) (hNowTop m hmN i)
    (fun j hj l=>(hP j hj l).2.1) hMass hcarrier (hCenter i).2.2
    (fun l hl=>hsep i l (Finset.mem_erase.mp hl).1) hLocal
  have hVar (i:Fin 4):0≤I i:=integral_nonneg_of_ae
    ((hP m hmN i).2.1.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
  have hV:0≤V:=div_nonneg (Finset.sum_nonneg (fun i _=>hVar i)) (sq_nonneg _)
  have hOpen (l:Fin 4):∀ᵐy∂(volume:Measure Plane),y∉Metric.ball (b l) (ell/16)→μ m l t y=0:=by
    filter_upwards [hLocal l] with y hy hout
    exact hy (fun hin=>hout (Metric.closedBall_subset_ball (by dsimp only [ell] at *;linarith only [hell]) hin))
  have hQ (i l:Fin 4) (hne:l≠i):‖Q i l‖≤K*I l:=by
    have hh:=PointwiseClusterReplacement.canonical_centroid_error (hNow1 m hmN l)
      (hNowTop m hmN l) (hP m hmN l).2.1 (hMass m hmN l)
      (div_pos hell (by norm_num:0<(16:ℝ))) hell
      (by linarith only [hell]:ell/16≤ell/4) (hOpen l)
      (by change ell≤‖b l-b i‖;rw [norm_sub_rev];exact hsep i l hne)
    dsimp only [Q,Γ]
    rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L m),hε l,mul_one]
    exact (mul_le_mul_of_nonneg_left hh.2 (Scales.Gamma_pos q L m).le).trans_eq
      (by dsimp only [K,I,variance,CorrectedEnergyStatic.center];ring)
  have hIdentity (i:Fin 4):r i=obs i+∑l∈Finset.univ.erase i,Q i l:=by
    dsimp only [r,obs,Q,point,W,F,Γ,b]
    simp_rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
    rw [Finset.sum_sub_distrib]
    simp only [HierarchyVelocitySplitting.nonself,sub_add_eq_sub_sub,sub_add_sub_cancel]
  have hEach (i:Fin 4):‖r i‖≤H*I i+∑l∈Finset.univ.erase i,K*I l:=by
    rw [hIdentity]
    exact (norm_add_le _ _).trans (add_le_add (hObserver i).2.2
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>hQ i l (Finset.mem_erase.mp hl).1))))
  have hComp:(∑i:Fin 4,∑l∈Finset.univ.erase i,I l)=3*A:=by
    have he (i:Fin 4):(∑l∈Finset.univ.erase i,I l)=A-I i:=Finset.sum_erase_eq_sub (Finset.mem_univ i)
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    dsimp only [A]
    ring
  have hBound:‖Rmean‖≤(HierarchyCentroidAverage.hessianConstant σ/(4*τ*d)+
      12*Scales.Gamma q L m/ell^3)*A:=by
    have hMean (v:Fin 4→Plane):SourceRigidResidual.mean v=(∑i:Fin 4,v i)/4:=by rw [Fin.sum_univ_four];rfl
    rw [show Rmean=SourceRigidResidual.mean r from rfl,hMean,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _=>hEach i))) (by norm_num:0≤(4:ℝ))).trans_eq
    simp_rw [←Finset.mul_sum]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hComp]
    dsimp only [H,K]
    field_simp
    ring
  refine ⟨fun i=>⟨(hCenter i).1,(hObserver i).1,(hObserver i).2.1⟩,hIdentity,hV,hBound,?_⟩
  intro k
  apply (mul_le_mul_of_nonneg_left hBound (div_pos (Scales.tau_pos q L m) (Scales.R_pos L k)).le).trans_eq
  dsimp only [d,τ,ell,V,Scales.tau,Scales.a]
  field_simp [(Scales.d_pos q L m).ne',(Scales.Gamma_pos q L m).ne',hσ.ne',
    (Scales.eta_pos q L m).ne',(Scales.R_pos L k).ne']
  ring

end EulerLean.Patch.HierarchyMeanPointRemainderAbsoluteC1
