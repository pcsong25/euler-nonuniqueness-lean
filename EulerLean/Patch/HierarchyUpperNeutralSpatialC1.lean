import EulerLean.Patch.HierarchyUpperNeutralVelocityC1
import EulerLean.Patch.SourceFourProbabilitySpatialFarfield

/-!
# Actual finite upper-source gradient and Hessian

Source printed48, spatial orders one and two of (5.14). Original tag
transport and honest whole macro-ball separation precede each actual
neutral-source jet. The signed tail is the literal inclusive upper sum.
Genuine tail L1/active clearance, global canonical identity and original
operator row integrability precede tail differentiation and finite norm
bounds. The original impulses, both pair products and all variances stay.
No current-zero impulse, derivative, growth or tail certificate is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperNeutralSpatialC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem bounds {T q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N k:ℕ} (hkn:k≤n)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z x:Plane)
    (hcarrier:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) :
    let ell:=Scales.R L k/2
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y • y
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let ωtail:=fun y:Plane=>∑j∈J,ω j y
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    (∀j∈J,Integrable (ω j) volume ∧
      Integrable (fun y:Plane=>ω j y • y) volume ∧
      Integrable (fun y:Plane=>ω j y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y • gradient (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y • secondOperator (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧ I j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b j i) ∧
    Integrable ωtail volume ∧
    (∀ᵐy∂(volume:Measure Plane),ωtail y≠0→ell≤‖x-y‖) ∧
    canonicalVelocity ωtail=U ∧
    Integrable (fun y:Plane=>ωtail y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y • gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y • secondOperator (x-y)) volume ∧
    (∫y:Plane,ωtail y • gradient (x-y))=∑j∈J,∫y:Plane,ω j y • gradient (x-y) ∧
    (∫y:Plane,ωtail y • secondOperator (x-y))=∑j∈J,∫y:Plane,ω j y • secondOperator (x-y) ∧
    HasFDerivAt U (∑j∈J,∫y:Plane,ω j y • gradient (x-y)) x ∧
    HasFDerivAt (fderiv ℝ U) (∑j∈J,∫y:Plane,ω j y • secondOperator (x-y)) x ∧
    ‖fderiv ℝ U x‖≤∑j∈J,(2*‖I j‖/ell^3+6*Scales.Gamma q L j*B j/ell^4) ∧
    ‖fderiv ℝ (fderiv ℝ U) x‖≤∑j∈J,(6*‖I j‖/ell^4+24*Scales.Gamma q L j*B j/ell^5) := by
  dsimp only
  classical
  let ell:=Scales.R L k/2
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let ωtail:=fun y:Plane=>∑j∈J,ω j y
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  have hell:0<ell:=half_pos (Scales.R_pos L k)
  have hjN (j:ℕ) (hj:j∈J):j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫y:Plane,μ j i t y)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hGap (j:ℕ) (hj:j∈J) (y:Plane)
      (hy:y∈Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)):ell≤‖x-y‖:=by
    have hkj:k<j:=(Nat.lt_succ_of_le hkn).trans_le (Finset.mem_Ico.mp hj).1
    have hRadius:Scales.R L j≤Scales.R L k:=
      StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le hkj.le
    have hh:=StoppedHierarchySeparation.ball_gap hL hδ hδmax (Nat.ne_of_lt hkj) Z x y hx hy
    simpa only [max_eq_left hRadius] using hh
  have hFar (j:ℕ) (hj:j∈J):=SourceFourProbabilitySpatialFarfield.bounds
    (hNowTop j (hjN j hj)) (fun i=>(hProb j (hjN j hj) i).2.1) (hMass j (hjN j hj))
    (mul_nonneg hδ (Scales.R_pos L j).le) hell (hcarrier j (hjN j hj)) (hGap j hj)
    (Scales.Gamma q L j)
  have hω1 (j:ℕ) (hj:j∈J):MemLp (ω j) 1 volume:=
    ClusterEnergy.memLp_vorticity _ _ (hNow1 j (hjN j hj))
  have hωTop (j:ℕ) (hj:j∈J):MemLp (ω j) ⊤ volume:=
    ClusterEnergy.memLp_vorticity _ _ (hNowTop j (hjN j hj))
  have hKI (j:ℕ) (hj:j∈J) (z:Plane):Integrable (fun y:Plane=>ω j y • kernel (z-y)) volume:=
    integrable_vorticity_smul_kernel_of_memLp_one_top (hω1 j hj) (hωTop j hj) z
  have hGI (j:ℕ) (hj:j∈J):Integrable (fun y:Plane=>ω j y • gradient (x-y)) volume:=by
    rcases hFar j hj with ⟨_,_,_,_,_,_,hG,_⟩
    exact hG
  have hHI (j:ℕ) (hj:j∈J):Integrable (fun y:Plane=>ω j y • secondOperator (x-y)) volume:=by
    rcases hFar j hj with ⟨_,_,_,_,_,_,_,hH,_⟩
    exact hH
  have hTailI:Integrable ωtail volume:=integrable_finsetSum J
    (fun j hj=>memLp_one_iff_integrable.mp (hω1 j hj))
  have hTailGap:∀ᵐy∂(volume:Measure Plane),ωtail y≠0→ell≤‖x-y‖:=by
    have hAll:∀ᵐy∂(volume:Measure Plane),∀j∈J,ω j y≠0→ell≤‖x-y‖:=
      (Finset.eventually_all J).mpr (fun j hj=>by
        rcases hFar j hj with ⟨_,_,_,hActive,_⟩
        exact hActive)
    filter_upwards [hAll] with y hy hactive
    by_contra hout
    apply hactive
    exact Finset.sum_eq_zero (fun j hj=>by
      by_contra hn
      exact hout (hy j hj hn))
  have hCanonical:canonicalVelocity ωtail=U:=by
    funext z
    change (∫y:Plane,(∑j∈J,ω j y) • kernel (z-y))=
      ∑j∈J,HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j z
    simp_rw [Finset.sum_smul]
    rw [integral_finsetSum J (fun j hj=>hKI j hj z)]
    apply Finset.sum_congr rfl
    intro j hj
    exact ClusterImpulse.canonical_vorticity (fun i=>Scales.Gamma q L j*strength i)
      (fun i=>μ j i t) (hNow1 j (hjN j hj)) (hNowTop j (hjN j hj)) z
  have hD:=OffSourceKernelIntegral.hasFDerivAt hTailI aemeasurable_id hell hTailGap
  simp only [id_eq] at hD
  have hH:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hTailI aemeasurable_id hell hTailGap
  simp only [id_eq] at hH
  let Lh:(Plane→L[ℝ]Plane)→L[ℝ](Plane→L[ℝ](Plane→L[ℝ]Plane)):=
    (ContinuousLinearMap.compL ℝ Plane Plane (Plane→L[ℝ]Plane)) antiLinearMap
  have hTailHI:Integrable (fun y:Plane=>ωtail y • secondOperator (x-y)) volume:=by
    simpa only [Lh,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using Lh.integrable_comp hH.1
  have hTailHEq:(∫y:Plane,ωtail y • secondOperator (x-y))=
      antiLinearMap.comp (∫y:Plane,ωtail y • antiLinear (2*Complex.I/(star (x-y))^3)):=by
    simpa only [Lh,map_smul,secondOperator,ContinuousLinearMap.compL_apply] using Lh.integral_comp_comm hH.1
  have hHJ:HasFDerivAt (fderiv ℝ (canonicalVelocity ωtail))
      (∫y:Plane,ωtail y • secondOperator (x-y)) x:=hTailHEq.symm ▸ hH.2
  have hGsum:(∫y:Plane,ωtail y • gradient (x-y))=
      ∑j∈J,∫y:Plane,ω j y • gradient (x-y):=by
    simp only [ωtail,Finset.sum_smul]
    exact integral_finsetSum J (fun j hj=>hGI j hj)
  have hHsum:(∫y:Plane,ωtail y • secondOperator (x-y))=
      ∑j∈J,∫y:Plane,ω j y • secondOperator (x-y):=by
    simp only [ωtail,Finset.sum_smul]
    exact integral_finsetSum J (fun j hj=>hHI j hj)
  have hUFD:HasFDerivAt U (∑j∈J,∫y:Plane,ω j y • gradient (x-y)) x:=by
    rw [←hCanonical]
    exact hGsum ▸ hD.2.2
  have hUHFD:HasFDerivAt (fderiv ℝ U) (∑j∈J,∫y:Plane,ω j y • secondOperator (x-y)) x:=by
    rw [←hCanonical]
    exact hHsum ▸ hHJ
  refine ⟨?_,hTailI,hTailGap,hCanonical,hD.1,hD.2.1,hTailHI,hGsum,hHsum,hUFD,hUHFD,?_,?_⟩
  · intro j hj
    rcases hFar j hj with ⟨_,_,_,_,hFirst,hK,hG,hH,hNeutral,hImpulse,_⟩
    exact ⟨memLp_one_iff_integrable.mp (hω1 j hj),hFirst,hK,hG,hH,hNeutral,hImpulse⟩
  · rw [hUFD.fderiv]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rcases hFar j hj with ⟨_,_,_,_,_,_,_,_,_,_,hFD,_,hDB,_⟩
    rw [←hFD.fderiv]
    simpa only [abs_of_pos (Scales.Gamma_pos q L j)] using hDB
  · rw [hUHFD.fderiv]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rcases hFar j hj with ⟨_,_,_,_,_,_,_,_,_,_,_,hHD,_,hHB⟩
    rw [←hHD.fderiv]
    simpa only [abs_of_pos (Scales.Gamma_pos q L j)] using hHB

end EulerLean.Patch.HierarchyUpperNeutralSpatialC1
