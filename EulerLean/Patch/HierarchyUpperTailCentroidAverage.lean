import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Vortex.SourceRigidResidual

/-! Own-history upper-tail centroid averages on the original physical clock.
Printed48,50--51. Current probability and BOTH first moments precede actual
centroid macro membership and field evaluation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperTailCentroidAverage
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open CanonicalSpatialRescaling
open scoped ENNReal

theorem bound {H q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {k n N:ℕ} (hkn:k<n) (hnN:n≤N)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun s=>canonicalVelocity (Ω s)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn H (μ m i) (μ₀ m i) X)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hpos:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ m i x)
    (hmass:∀m≤N,∀i,(∫x:Plane,μ₀ m i x)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) H) (Z:Plane)
    (hcarrier:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ m i t x=0):
    let b:=fun m i=>center (μ m i t)
    let c:=fun m=>SourceRigidResidual.mean (b m)
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫x:Plane,ω j x • x
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    (∀m≤N,∀i,MemLp (μ m i t) 1 volume ∧ MemLp (μ m i t) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ m i t x) ∧ (∫x:Plane,μ m i t x)=1 ∧
      Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ m i t) x • x) volume ∧
      center (density (Scales.d q L m) 1 (μ m i t))=(Scales.d q L m)⁻¹ • b m i ∧
      b m i∈Metric.closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀m≤N,∀i,Integrable (fun x:Plane=>μ m i t x*‖x-b m i‖^2) volume ∧
      0≤variance (μ m i t)) ∧
    (∀j∈J,0≤B j) ∧
    (Scales.tau q L n/Scales.R L k)*‖SourceRigidResidual.mean (fun i=>U (b k i))-
      SourceRigidResidual.mean (fun i=>U (b n i))‖≤
      8*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J,‖I j‖)+
      32*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*B j):=by
  dsimp only
  classical
  let b:=fun m i=>center (μ m i t)
  let c:=fun m=>SourceRigidResidual.mean (b m)
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫x:Plane,ω j x • x
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  let τ:=Scales.tau q L n
  let Rn:=Scales.R L n
  let Rk:=Scales.R L k
  let cap:=4*(τ/Rn^3)*(∑j∈J,‖I j‖)+16*(τ/Rn^4)*(∑j∈J,Scales.Gamma q L j*B j)
  have hNow1 (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (h1 m hm i) t ht).1
  have hNowTop (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (hTop m hm i) t ht).1
  have hProb (m:ℕ) (hm:m≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr m hm i t ht) (memLp_one_iff_integrable.mp (h1 m hm i)) (hpos m hm i)
  have hMass (m:ℕ) (hm:m≤N) (i:Fin 4):(∫x:Plane,μ m i t x)=1:=
    (hProb m hm i).2.2.trans (hmass m hm i)
  have hMom (m:ℕ) (hm:m≤N) (i:Fin 4):=
    SourceProbabilityMoments.centroid (Scales.d_pos q L m) (hNowTop m hm i) (hcarrier m hm i)
  have hBall (m:ℕ) (hm:m≤N) (i:Fin 4):=
    SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 m hm i) (hNowTop m hm i)
      (hProb m hm i).2.1 (hMass m hm i) (mul_nonneg hδ (Scales.R_pos L m).le) (hcarrier m hm i)
  have hVar (m:ℕ) (hm:m≤N) (i:Fin 4):=
    SourceProbabilityMoments.centered_moment (Scales.d_pos q L m) (hNowTop m hm i)
      (hcarrier m hm i) (hProb m hm i).2.1 2
  have hVarPos (m:ℕ) (hm:m≤N) (i:Fin 4):0≤variance (μ m i t):=(hVar m hm i).2.2.2.2.2.2.1
  have hB (j:ℕ) (hj:j∈J):0≤B j:=by
    have hv:0≤∑i:Fin 4,variance (μ j i t):=Finset.sum_nonneg
      (fun i _=>hVarPos j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) i)
    dsimp only [B]
    positivity
  have hR:Rn≤Rk:=StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hRatio:τ/Rk≤τ/Rn:=div_le_div_of_nonneg_left (Scales.tau_pos q L n).le (Scales.R_pos L n) hR
  have hEach (m:ℕ) (hm:m≤n) (i:Fin 4):(τ/Rk)*‖U (b m i)‖≤cap:=by
    have hmN:m≤N:=hm.trans hnN
    have hx:b m i∈Metric.closedBall (Z+(Scales.R L m:Plane)) (2*δ*Scales.R L m):=by
      apply Metric.closedBall_subset_closedBall _ (hBall m hmN i).2.2
      nlinarith only [mul_nonneg hδ (Scales.R_pos L m).le]
    have hData:=HierarchyUpperNeutralNormalizedC1.bounds (q:=q) (n:=n) (N:=N) hL hδ hδmax hm
      hflow μ μ₀ htr h1 hTop hpos hmass t ht Z (b m i) hcarrier hx
    exact (mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)).trans hData.2.2.2.1
  have hMean (m:ℕ) (hm:m≤n):(τ/Rk)*‖SourceRigidResidual.mean (fun i=>U (b m i))‖≤cap:=by
    have he (f:Fin 4→Plane):SourceRigidResidual.mean f=(∑i:Fin 4,f i)/4:=by
      rw [Fin.sum_univ_four]
      rfl
    rw [he,norm_div]
    norm_num only [Complex.norm_ofNat]
    calc
      _≤(τ/Rk)*((∑i:Fin 4,‖U (b m i)‖)/4):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num))
        (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
      _=(∑i:Fin 4,(τ/Rk)*‖U (b m i)‖)/4:=by rw [←mul_div_assoc,Finset.mul_sum]
      _≤(∑i:Fin 4,cap)/4:=div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun i _=>hEach m hm i)) (by norm_num)
      _=cap:=by simp
  refine ⟨fun m hm i=>⟨hNow1 m hm i,hNowTop m hm i,(hProb m hm i).2.1,hMass m hm i,
    (hMom m hm i).1,(hMom m hm i).2.1,(hMom m hm i).2.2,(hBall m hm i).2.2⟩,
    fun m hm i=>⟨(hVar m hm i).2.2.2.1,hVarPos m hm i⟩,hB,?_⟩
  calc
    _≤(τ/Rk)*(‖SourceRigidResidual.mean (fun i=>U (b k i))‖+
        ‖SourceRigidResidual.mean (fun i=>U (b n i))‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
    _≤cap+cap:=by rw [mul_add];exact add_le_add (hMean k hkn.le) (hMean n le_rfl)
    _=_:=by
      change cap+cap=8*(τ/Rn^3)*(∑j∈J,‖I j‖)+32*(τ/Rn^4)*(∑j∈J,Scales.Gamma q L j*B j)
      dsimp only [cap]
      ring

end EulerLean.Patch.HierarchyUpperTailCentroidAverage
