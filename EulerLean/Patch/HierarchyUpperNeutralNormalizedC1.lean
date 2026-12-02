import EulerLean.Patch.HierarchyUpperNeutralSpatialC1

/-!
# Original physical normalizations of the actual finite upper-source field

Source printed48, the three literal orders in (5.14). Original transport,
current positive probabilities and actual neutral moments precede all
bounds. The entire signed tail and its true spatial jets are retained.
No graph, stage budget, impulse law, moment cap or Gaussian envelope is
assumed or concluded. Each history keeps its own original cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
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
    ((∀j∈J,Integrable (ω j) volume ∧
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
    ‖fderiv ℝ (fderiv ℝ U) x‖≤∑j∈J,(6*‖I j‖/ell^4+24*Scales.Gamma q L j*B j/ell^5)) ∧
    ((∀j∈J,
      Integrable (fun y:Plane=>ω j y • y) volume ∧
      Integrable (fun y:Plane=>ω j y • kernel (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧ I j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b j i ∧
      HierarchyVelocitySplitting.configuration q L strength (fun j i=>μ j i t) j x=canonicalVelocity (ω j) x ∧
      ‖canonicalVelocity (ω j) x‖≤‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3) ∧
    ‖HierarchyNormalizedRemoteSplit.upper q L N n strength μ t x‖≤
      ∑j∈J,(‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3)) ∧
    (∀j∈J,0≤B j) ∧
    (Scales.tau q L n/Scales.R L n)*‖U x‖≤
      4*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J,‖I j‖)+
      16*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*B j) ∧
    Scales.tau q L n*‖fderiv ℝ U x‖≤
      16*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J,‖I j‖)+
      96*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*B j) ∧
    (Scales.tau q L n*Scales.R L n)*‖fderiv ℝ (fderiv ℝ U) x‖≤
      96*(Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J,‖I j‖)+
      768*(Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*B j) := by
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
  have hSpatial:=HierarchyUpperNeutralSpatialC1.bounds (q:=q) hL hδ hδmax hkn hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z x hcarrier hx
  have hVelocity:=HierarchyUpperNeutralVelocityC1.bound (q:=q) hL hδ hδmax hkn hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z x hcarrier hx
  have hVar (j:ℕ) (hj:j≤N) (i:Fin 4):0≤variance (μ j i t):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
    exact integral_nonneg_of_ae (hp.2.1.mono (fun y hy=>mul_nonneg hy (sq_nonneg _)))
  have hB (j:ℕ) (hj:j∈J):0≤B j:=by
    have hv:0≤∑i:Fin 4,variance (μ j i t):=Finset.sum_nonneg
      (fun i _=>hVar j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) i)
    dsimp only [B]
    positivity
  let SI:=∑j∈J,‖I j‖
  let SB:=∑j∈J,Scales.Gamma q L j*B j
  have hSI:0≤SI:=Finset.sum_nonneg (fun j _=>norm_nonneg _)
  have hSB:0≤SB:=Finset.sum_nonneg (fun j hj=>mul_nonneg (Scales.Gamma_pos q L j).le (hB j hj))
  have hSum (a b:ℝ) (p r:ℕ):
      (∑j∈J,(a*‖I j‖/ell^p+b*Scales.Gamma q L j*B j/ell^r))=
        a*SI/ell^p+b*SB/ell^r:=by
    simp only [SI,SB,Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,mul_assoc]
  have hV:‖U x‖≤SI/ell^2+2*SB/ell^3:=by
    calc
      _≤∑j∈J,(‖I j‖/ell^2+2*Scales.Gamma q L j*B j/ell^3):=hVelocity.2
      _=_:=by simpa only [one_mul] using hSum 1 2 2 3
  have hSpatialKeep:=hSpatial
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hD,hH⟩:=hSpatial
  rw [hSum 2 6 3 4] at hD
  rw [hSum 6 24 4 5] at hH
  have hR:Scales.R L n≤Scales.R L k:=
    StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le hkn
  have hDiv (v:ℝ) (hv:0≤v) (p:ℕ):v/ell^p≤v/(Scales.R L n/2)^p:=
    div_le_div_of_nonneg_left hv (pow_pos (half_pos (Scales.R_pos L n)) p)
      (pow_le_pow_left₀ (half_pos (Scales.R_pos L n)).le (div_le_div_of_nonneg_right hR (by norm_num)) p)
  have hVn:=mul_le_mul_of_nonneg_left
    (hV.trans (add_le_add (hDiv SI hSI 2) (hDiv (2*SB) (mul_nonneg (by norm_num) hSB) 3)))
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L n)).le
  have hDn:=mul_le_mul_of_nonneg_left
    (hD.trans (add_le_add (hDiv (2*SI) (mul_nonneg (by norm_num) hSI) 3)
      (hDiv (6*SB) (mul_nonneg (by norm_num) hSB) 4))) (Scales.tau_pos q L n).le
  have hHn:=mul_le_mul_of_nonneg_left
    (hH.trans (add_le_add (hDiv (6*SI) (mul_nonneg (by norm_num) hSI) 4)
      (hDiv (24*SB) (mul_nonneg (by norm_num) hSB) 5)))
    (mul_pos (Scales.tau_pos q L n) (Scales.R_pos L n)).le
  refine ⟨hSpatialKeep,hVelocity,hB,?_,?_,?_⟩
  · calc
      _≤(Scales.tau q L n/Scales.R L n)*(SI/(Scales.R L n/2)^2+2*SB/(Scales.R L n/2)^3):=hVn
      _=_:=by dsimp only [SI,SB]; field_simp [(Scales.R_pos L n).ne']; ring
  · calc
      _≤Scales.tau q L n*(2*SI/(Scales.R L n/2)^3+6*SB/(Scales.R L n/2)^4):=hDn
      _=_:=by dsimp only [SI,SB]; field_simp [(Scales.R_pos L n).ne']; ring
  · calc
      _≤(Scales.tau q L n*Scales.R L n)*(6*SI/(Scales.R L n/2)^4+24*SB/(Scales.R L n/2)^5):=hHn
      _=_:=by dsimp only [SI,SB]; field_simp [(Scales.R_pos L n).ne']; ring

end EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
