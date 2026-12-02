import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
import EulerLean.Patch.SeparatedCanonicalAllDerivatives
import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-!
# Actual upper field about the physical unsigned mean

Source printed51--54. Original transport and closed macro carriers give
current probabilities and genuine first moments before either mean is used.
The honest scalar margin places the WHOLE observing mean ball in the existing
macro region. True finite upper-field jets and the original neutral impulse/
grouped-cost sums precede spatial recentering and both Taylor estimates.
The projection constant is fixed before all hierarchy and history data.
No graph, phase, current-zero impulse, stage or error envelope is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperMeanAffineC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open Vortex.FullChartSmooth Vortex.SourceProjectedExteriorDifference
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- Transparent OUTPUT for the actual frozen-query affine Taylor field. -/
def TaylorData (Cproj d τ R M1 M2:ℝ) (U:Plane→Plane) (c:Plane):Prop:=
  let H:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
  let K:=fun z:Plane=>τ • fderiv ℝ U c z
  let Q:=H-K
  H 0=0 ∧ Q 0=0 ∧ fderiv ℝ Q 0=0 ∧
  (∀z∈Metric.closedBall (0:Plane) 2,
    HasFDerivAt H (τ • fderiv ℝ U (c+d • z)) z ∧
    HasFDerivAt Q (τ • (fderiv ℝ U (c+d • z)-fderiv ℝ U c)) z ∧
    ‖fderiv ℝ H z‖≤M1 ∧
    ‖fderiv ℝ Q z‖≤(d/R)*M2*‖z‖ ∧
    ‖Q z‖≤(d/R)*M2*‖z‖^2) ∧
  (∀(θ₀:ℝ) (p:Parameters),p.1∈smallSaddleBox→
    |p.2.1-θ₀|≤Real.pi/8→‖p.2.2‖≤1/16→
    |projected θ₀ p H-projected θ₀ p K|≤2*Cproj*(d/R)*M2)

/-- One universal projection constant, then the original closed-query data.
The sums retain the literal original cutoff, actual signed impulses, BOTH
neutral pair products and all four current variances. -/
theorem exists_bound : ∃Cproj:ℝ,0<Cproj ∧
    ∀ {T q L δ:ℝ},Real.log 8≤L→0≤δ→δ≤1/64→
    ∀{n N:ℕ},n≤N→
    ∀{Ω:ℝ→Plane→ℝ}{X Y:ℝ→Plane→Plane},
    Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y→
    ∀(μ:ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:ℕ→Fin 4→Plane→ℝ),
    (∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)→
    (∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)→
    (∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)→
    (∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)→
    (∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)→
    ∀(t:ℝ),t∈Icc (0:ℝ) T→∀(Z:Plane),
    (∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t y=0)→
    2*Scales.d q L n≤δ*Scales.R L n→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let R:=Scales.R L n
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
    let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
    let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y • y
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    (∀i,Integrable (fun y:Plane=>μ n i t y • y) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b n i ∧
      b n i∈Metric.closedBall (Z+(R:Plane)) (δ*R)) ∧
    c n∈Metric.closedBall (Z+(R:Plane)) (δ*R) ∧ m=d⁻¹ • c n ∧
    (∀x∈Metric.closedBall (c n) (2*d),
      ContDiffAt ℝ 2 U x ∧ HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2) ∧
    0≤M1 ∧ 0≤M2 ∧ TaylorData Cproj d τ R M1 M2 U (c n) ∧
    (∀(tin s:ℝ),SourceNormalizationJetsC1.time tin τ s=t→
      HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m=
        fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n))) := by
  obtain ⟨Cproj,hCproj,hProj⟩:=SourceProjectedExteriorDifference.exists_bound
  refine ⟨Cproj,hCproj,?_⟩
  intro T q L δ hL hδ hδmax n N hnN Ω X Y hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier hSize
  dsimp only
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
  let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hR:0<R:=Scales.R_pos L n
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMom (i:Fin 4):Integrable (fun y:Plane=>μ n i t y • y) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b n i ∧
      b n i∈Metric.closedBall (Z+(R:Plane)) (δ*R):=by
    have hp:=hProb n hnN i
    have hc:=SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 n hnN i)
      (hNowTop n hnN i) hp.2.1 (hp.2.2.trans (hmass n hnN i))
      (mul_nonneg hδ hR.le) (hcarrier n hnN i)
    have hs:=SpatialDensityMoments.first_moment hd hc.1
    exact ⟨hc.1,hs.1,hs.2,hc.2.2⟩
  have hc:c n∈Metric.closedBall (Z+(R:Plane)) (δ*R):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b n) (fun i=>(hMom i).2.2.2)
  have hm:m=d⁻¹ • c n:=by
    dsimp only [m,c]
    rw [(hMom 0).2.2.1,(hMom 1).2.2.1,(hMom 2).2.2.1,(hMom 3).2.2.1]
    simp only [Vortex.centroid,Complex.real_smul,Complex.ofReal_inv]
    ring
  have hBall (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      x∈Metric.closedBall (Z+(R:Plane)) (2*δ*R):=by
    have hh:=norm_sub_le_norm_sub_add_norm_sub x (c n) (Z+(R:Plane))
    have hx':‖x-c n‖≤2*d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hc':‖c n-(Z+(R:Plane))‖≤δ*R:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hc
    rw [Metric.mem_closedBall,dist_eq_norm]
    nlinarith only [hh,hx',hc',hSize]
  have hAt (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):=
    HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax (n:=n) le_rfl
      hflow μ μ₀ htr h1 hTop hpos hmass t ht Z x hcarrier (hBall x hx)
  have hSmooth (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):ContDiffAt ℝ 2 U x:=by
    have hSingle (j:ℕ) (hj:j∈J) (i:Fin 4):ContDiffAt ℝ 2 (canonicalVelocity (μ j i t)) x:=by
      have hjN:j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      have hnj:n≠j:=Nat.ne_of_lt ((Finset.mem_Ico.mp hj).1)
      have hp:=hProb j hjN i
      have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnj Z x
        (hBall x hx) (hcarrier j hjN i)
      have hs:=SeparatedCanonicalAllDerivatives.all_orders hp.1 hp.2.1
        (hp.2.2.trans (hmass j hjN i))
        (half_pos (lt_of_lt_of_le hR (le_max_left R (Scales.R L j)))) hg 0
      exact hs.2.2.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
    exact ContDiffAt.sum (fun j hj=>ContDiffAt.sum (fun i (_:i∈Finset.univ)=>
      (hSingle j hj i).const_smul (Scales.Gamma q L j*strength i)))
  have hZero:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hcBall:c n∈Metric.closedBall (c n) (2*d):=Metric.mem_closedBall_self (by positivity)
  have hM1:0≤M1:=(mul_nonneg hτ.le (norm_nonneg _)).trans (hAt (c n) hcBall).2.2.2.2.1
  have hM2:0≤M2:=(mul_nonneg (mul_pos hτ hR).le (norm_nonneg _)).trans (hAt (c n) hcBall).2.2.2.2.2
  have hPhysical (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      ContDiffAt ℝ 2 U x ∧ HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2:=by
    have hs:=hSmooth x hx
    exact ⟨hs,(hs.differentiableAt (by norm_num)).hasFDerivAt,
      ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt,
      (hAt x hx).2.2.2.2.1,(hAt x hx).2.2.2.2.2⟩
  let H:=fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n))
  let K:=fun z:Plane=>τ • fderiv ℝ U (c n) z
  let Q:=H-K
  have hPoint (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      c n+d • z∈Metric.closedBall (c n) (2*d):=by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    nlinarith only [hz',hd]
  have hHJ (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt H (τ • fderiv ℝ U (c n+d • z)) z:=by
    have hAffine:HasFDerivAt (fun z:Plane=>c n+d • z) (d • ContinuousLinearMap.id ℝ Plane) z:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
    have hh:=(((hPhysical _ (hPoint z hz)).2.1.comp z hAffine).sub_const (U (c n))).const_smul (τ/d)
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
  have hKJ (z:Plane):HasFDerivAt K (τ • fderiv ℝ U (c n)) z:=
    (fderiv ℝ U (c n)).hasFDerivAt.const_smul τ
  have hQJ (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt Q (τ • (fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n))) z:=by
    simpa only [smul_sub] using (hHJ z hz).sub (hKJ z)
  have hHess (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      ‖fderiv ℝ (fderiv ℝ U) x‖≤M2/(τ*R):=
    (le_div_iff₀ (mul_pos hτ hR)).mpr (by simpa only [mul_comm] using (hPhysical x hx).2.2.2.2)
  have hDU (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n)‖≤(M2/(τ*R))*(d*‖z‖):=by
    have hh:=(convex_closedBall (c n) (2*d)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hPhysical x hx).2.2.1.differentiableAt) hHess hcBall (hPoint z hz)
    simpa only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le] using hh
  have hRows (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt H (τ • fderiv ℝ U (c n+d • z)) z ∧
      HasFDerivAt Q (τ • (fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n))) z ∧
      ‖fderiv ℝ H z‖≤M1 ∧ ‖fderiv ℝ Q z‖≤(d/R)*M2*‖z‖ ∧
      ‖Q z‖≤(d/R)*M2*‖z‖^2:=by
    refine ⟨hHJ z hz,hQJ z hz,?_,?_,?_⟩
    · rw [(hHJ z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (hPhysical _ (hPoint z hz)).2.2.2.1
    · rw [(hQJ z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (mul_le_mul_of_nonneg_left (hDU z hz) hτ.le).trans_eq (by field_simp)
    · have hh:=NeutralClusterVelocityTaylor.convex_remainder_bound
        (convex_closedBall (c n) (2*d)) hSmooth hHess hcBall (hPoint z hz)
      have he:Q z=(τ/d) • (U (c n+d • z)-U (c n)-fderiv ℝ U (c n) (d • z)):=by
        dsimp only [Q,H,K,Pi.sub_apply]
        simp only [map_smul,smul_sub,smul_smul,div_mul_cancel₀ _ hd.ne']
      rw [he,norm_smul,Real.norm_of_nonneg (div_pos hτ hd).le]
      have hh':‖U (c n+d • z)-U (c n)-fderiv ℝ U (c n) (d • z)‖≤
          (M2/(τ*R))*(d*‖z‖)^2:=by
        simpa only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le] using hh
      exact (mul_le_mul_of_nonneg_left hh' (div_pos hτ hd).le).trans_eq
        (by field_simp)
  have hTaylor:TaylorData Cproj d τ R M1 M2 U (c n):=by
    dsimp only [TaylorData]
    refine ⟨?_,?_,?_,hRows,?_⟩
    · simp only [smul_zero,add_zero,sub_self]
    · simp only [Pi.sub_apply,smul_zero,add_zero,sub_self,map_zero]
    · rw [(hQJ 0 hZero).fderiv]
      simp only [smul_zero,add_zero,sub_self]
    · intro θ₀ p hp hpθ hpξ
      have hBound:=hProj θ₀ p p H K M1 (2*(d/R)*M2) hp hp hpθ hpθ hpξ hpξ
        (fun z hz=>(hHJ z hz).differentiableAt) (fun z hz=>(hRows z hz).2.2.1)
        (fun z hz=>(hQJ z hz).differentiableAt) (fun z hz=>by
          exact (hRows z hz).2.2.2.1.trans (by
            have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
            nlinarith only [hz',mul_nonneg (div_pos hd hR).le hM2]))
      exact hBound.trans_eq (by simp only [sub_self,norm_zero,mul_zero,zero_add]; ring)
  refine ⟨hMom,hc,hm,hPhysical,hM1,hM2,hTaylor,?_⟩
  intro tin s hs
  change SourceNormalizationJetsC1.time tin τ s=t at hs
  funext z
  change HierarchyNormalizedRemoteSplit.centered tin τ d
    (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m z=H z
  simp only [HierarchyNormalizedRemoteSplit.centered,H,hs,hm,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  rfl

end EulerLean.Patch.HierarchyUpperMeanAffineC1
