import EulerLean.Patch.SourceFourProbabilityFarfield
import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Patch.StoppedHierarchySeparation
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual finite upper-source velocity from grouped neutral moments

Source printed48, order zero of (5.14). Original tag transport derives
current probabilities; Gaussian macro separation gives clearance on the
WHOLE source ball for every observing index k<=n. The literal inclusive
cutoff and all four signed components remain in the actual upper field.
The bound retains every donor's actual impulse and grouped pair cost.
No outgoing geometry, initial/current-zero impulse or tail envelope is
assumed. Different histories retain their own original finite tails.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperNeutralVelocityC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open scoped ENNReal Topology

theorem bound {T q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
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
    (∀j∈Finset.Ico (n+1) (N+1),
      Integrable (fun y:Plane=>ω j y • y) volume ∧
      Integrable (fun y:Plane=>ω j y • kernel (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧ I j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b j i ∧
      HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j x=canonicalVelocity (ω j) x ∧
      ‖canonicalVelocity (ω j) x‖≤‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3) ∧
    ‖HierarchyNormalizedRemoteSplit.upper q L N n strength μ t x‖≤
      ∑j∈Finset.Ico (n+1) (N+1),(‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3) := by
  dsimp only
  let ell:=Scales.R L k/2
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  have hell:0<ell:=half_pos (Scales.R_pos L k)
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫y:Plane,μ j i t y)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hEach (j:ℕ) (hj:j∈Finset.Ico (n+1) (N+1)) :
      Integrable (fun y:Plane=>ω j y • y) volume ∧
      Integrable (fun y:Plane=>ω j y • kernel (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧
      (∫y:Plane,ω j y • y)=∑i:Fin 4,(Scales.Gamma q L j*strength i) • center (μ j i t) ∧
      HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j x=canonicalVelocity (ω j) x ∧
      ‖canonicalVelocity (ω j) x‖≤‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3 := by
    have hjN:j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    have hkj:k<j:=(Nat.lt_succ_of_le hkn).trans_le (Finset.mem_Ico.mp hj).1
    have hRadius:Scales.R L j≤Scales.R L k:=
      StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le hkj.le
    have hGap (y:Plane)
        (hy:y∈Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)) :ell≤‖x-y‖:=by
      have hh:=StoppedHierarchySeparation.ball_gap hL hδ hδmax (Nat.ne_of_lt hkj) Z x y hx hy
      simpa only [max_eq_left hRadius] using hh
    have hFar:=SourceFourProbabilityFarfield.bound (hNowTop j hjN)
      (fun i=>(hProb j hjN i).2.1) (hMass j hjN)
      (mul_nonneg hδ (Scales.R_pos L j).le) hell (hcarrier j hjN) hGap (Scales.Gamma q L j)
    have hCanonical:HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j x=
        canonicalVelocity (ω j) x:=
      (ClusterImpulse.canonical_vorticity (fun i=>Scales.Gamma q L j*strength i)
        (fun i=>μ j i t) (hNow1 j hjN) (hNowTop j hjN) x).symm
    refine ⟨hFar.2.2.1,hFar.2.2.2.1,hFar.2.2.2.2.1,hFar.2.2.2.2.2.1,hCanonical,?_⟩
    simpa only [abs_of_pos (Scales.Gamma_pos q L j)] using hFar.2.2.2.2.2.2
  refine ⟨hEach,?_⟩
  change ‖∑j∈Finset.Ico (n+1) (N+1),
    HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j x‖≤_
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [(hEach j hj).2.2.2.2.1]
  exact (hEach j hj).2.2.2.2.2

end EulerLean.Patch.HierarchyUpperNeutralVelocityC1
