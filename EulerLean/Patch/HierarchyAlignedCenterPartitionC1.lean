import EulerLean.Patch.HierarchyAlignedMeanEndpointEquationC1

/-! Actual reduced-mean/point/shape/fine/upper decomposition for the
aligned-center row, source printed50--51. All rates are derivatives of
actual transported unsigned means. Each history keeps its own cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAlignedCenterPartitionC1
open Set Filter MeasureTheory Euler TransportMoment Vortex
open scoped ENNReal Topology

private theorem mean_sum (s:Finset ℕ) (f:ℕ→Fin 4→Plane):
    SourceRigidResidual.mean (fun i=>∑j∈s,f j i)=
      ∑j∈s,SourceRigidResidual.mean (f j):=by
  unfold SourceRigidResidual.mean Vortex.centroid
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.sum_div]

private theorem partition (u:ℕ→Plane→Plane) (b:ℕ→Fin 4→Plane) (v:ℕ→Plane)
    {k n N:ℕ} (hkn:k<n) (hnN:n≤N):
    let c:=fun m=>SourceRigidResidual.mean (b m)
    let remote:=fun m x=>∑j∈(Finset.range (N+1)).erase m,u j x
    let A:=fun m j=>SourceRigidResidual.mean (fun i=>u j (b m i))
    let E:=fun m j=>A m j-u j (c m)
    let w:=fun m=>v m-SourceRigidResidual.mean (fun i=>remote m (b m i))
    let P:=(∑j∈(Finset.range n).erase k,(u j (c k)-u j (c n)))-u k (c n)
    let S:=(∑j∈(Finset.range n).erase k,(E k j-E n j))-E n k
    let upper:=fun x=>∑j∈Finset.Ico (n+1) (N+1),u j x
    let T:=SourceRigidResidual.mean (fun i=>upper (b k i))-
      SourceRigidResidual.mean (fun i=>upper (b n i))
    v k-v n=w k-w n+P+S+A k n+T:=by
  dsimp only
  let c:=fun m=>SourceRigidResidual.mean (b m)
  let A:=fun m j=>SourceRigidResidual.mean (fun i=>u j (b m i))
  let E:=fun m j=>A m j-u j (c m)
  let F:=fun m=>∑j∈Finset.range (N+1),A m j
  have hRemote (m:ℕ) (hm:m≤N):
      SourceRigidResidual.mean (fun i=>∑j∈(Finset.range (N+1)).erase m,u j (b m i))=
        F m-A m m:=by
    rw [mean_sum]
    exact Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [hRemote k (hkn.le.trans hnN),hRemote n hnN,mean_sum,mean_sum,←Finset.sum_sub_distrib]
  have hCross:
      ((∑j∈(Finset.range n).erase k,(u j (c k)-u j (c n)))-u k (c n))+
        ((∑j∈(Finset.range n).erase k,(E k j-E n j))-E n k)=
      (∑j∈(Finset.range n).erase k,(A k j-A n j))-A n k:=by
    have hEach (j:ℕ):(u j (c k)-u j (c n))+(E k j-E n j)=A k j-A n j:=by
      dsimp only [E]
      rw [sub_sub_sub_comm,add_sub_cancel]
    rw [sub_add_sub_comm,←Finset.sum_add_distrib]
    simp only [hEach,E,add_sub_cancel]
  change v k-v n=(v k-(F k-A k k))-(v n-(F n-A n n))+
    ((∑j∈(Finset.range n).erase k,(u j (c k)-u j (c n)))-u k (c n))+
    ((∑j∈(Finset.range n).erase k,(E k j-E n j))-E n k)+A k n+
      ∑j∈Finset.Ico (n+1) (N+1),(A k j-A n j)
  rw [add_assoc ((v k-(F k-A k k))-(v n-(F n-A n n))),hCross]
  have hEnd:=HierarchyMeanEndpointAlgebra.endpoint_split A hkn hnN
  rw [Finset.sum_sub_distrib] at hEnd
  change F k-F n=_ at hEnd
  have hTail:
      (∑j∈(Finset.range n).erase k,(A k j-A n j))-A n k+A k n+
        (∑j∈Finset.Ico (n+1) (N+1),(A k j-A n j))=(F k-F n)-(A k k-A n n):=by
    apply eq_sub_iff_add_eq.mpr
    calc
      _=A k k-A n n+(∑j∈(Finset.range n).erase k,(A k j-A n j))-A n k+A k n+
          (∑j∈Finset.Ico (n+1) (N+1),(A k j-A n j)):=by
        simp only [sub_eq_add_neg]
        ac_rfl
      _=F k-F n:=hEnd.symm
  calc
    _=(v k-(F k-A k k))-(v n-(F n-A n n))+((F k-F n)-(A k k-A n n)):=by
      rw [←sub_sub_sub_comm (F k) (A k k) (F n) (A n n),
        sub_sub_sub_comm (v k) (F k-A k k) (v n) (F n-A n n),sub_add_cancel]
    _=_:=by rw [←hTail];simp only [add_assoc]


theorem source_data {q L T:ℝ} (hT:0<T) {H:Fin 2→ℝ} (hTH:∀h,T≤H h)
    {N:Fin 2→ℕ} {k n:ℕ} (hkn:k<n) (hnN:∀h,n≤N h) (ε:Fin 4→ℝ)
    {Ω:Fin 2→ℝ→Plane→ℝ} {Ω₀:Fin 2→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn (H h) (Ω h) (Ω₀ h) (X h))
    (hΩ1:∀h,MemLp (Ω₀ h) 1 volume) (hΩTop:∀h,MemLp (Ω₀ h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (hInit:∀h,Ω₀ h=ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) ε (μ₀ h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hCS:∀h m,m≤N h→∀i,HasCompactSupport (μ₀ h m i))
    (hμ:∀h m,m≤N h→∀i,AEStronglyMeasurable (Function.uncurry (μ h m i))
      (((volume:Measure ℝ).restrict (Icc 0 (H h))).prod (volume:Measure Plane))):
    let b:=fun h m i t=>TransportMoment.centroid (μ h m i) t
    let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
    let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
    let v:=fun h m t=>deriv (c h m) t
    let A:=fun h m j t=>SourceRigidResidual.mean (fun i=>u h j t (b h m i t))
    let E:=fun h m j t=>A h m j t-u h j t (c h m t)
    let remote:=fun h m t x=>∑j∈(Finset.range (N h+1)).erase m,u h j t x
    let w:=fun h m t=>v h m t-SourceRigidResidual.mean (fun i=>remote h m t (b h m i t))
    let P:=fun h t=>(∑j∈(Finset.range n).erase k,(u h j t (c h k t)-u h j t (c h n t)))-
      u h k t (c h n t)
    let S:=fun h t=>(∑j∈(Finset.range n).erase k,(E h k j t-E h n j t))-E h n k t
    let upper:=fun h t x=>∑j∈Finset.Ico (n+1) (N h+1),u h j t x
    let tail:=fun h t=>SourceRigidResidual.mean (fun i=>upper h t (b h k i t))-
      SourceRigidResidual.mean (fun i=>upper h t (b h n i t))
    let D:=fun h t=>w h k t-w h n t+P h t+S h t+A h k n t+tail h t
    let r:=fun t=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i t) n k
    ∀t∈Ioo (0:ℝ) T,
      (∀h m,m≤N h→∀i j,j≤N h→
        Integrable (fun x:Plane=>μ h m i t x • u h j t x) volume) ∧
      (∀h m,m≤N h→HasDerivAt (c h m) (v h m t) t) ∧
      (∀h,v h k t-v h n t=D h t) ∧
      HasDerivAt r ((Scales.R L k)⁻¹ • (D 0 t-D 1 t)) t ∧
      HasDerivAt (fun s=>r (Scales.tau q L n*s))
        ((Scales.tau q L n/Scales.R L k) • (D 0 t-D 1 t)) (t/Scales.tau q L n):=by
  dsimp only
  let b:=fun h m i t=>TransportMoment.centroid (μ h m i) t
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
  let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
  let v:=fun h m t=>deriv (c h m) t
  let A:=fun h m j t=>SourceRigidResidual.mean (fun i=>u h j t (b h m i t))
  let E:=fun h m j t=>A h m j t-u h j t (c h m t)
  let remote:=fun h m t x=>∑j∈(Finset.range (N h+1)).erase m,u h j t x
  let w:=fun h m t=>v h m t-SourceRigidResidual.mean (fun i=>remote h m t (b h m i t))
  let P:=fun h t=>(∑j∈(Finset.range n).erase k,(u h j t (c h k t)-u h j t (c h n t)))-
    u h k t (c h n t)
  let S:=fun h t=>(∑j∈(Finset.range n).erase k,(E h k j t-E h n j t))-E h n k t
  let upper:=fun h t x=>∑j∈Finset.Ico (n+1) (N h+1),u h j t x
  let tail:=fun h t=>SourceRigidResidual.mean (fun i=>upper h t (b h k i t))-
    SourceRigidResidual.mean (fun i=>upper h t (b h n i t))
  let D:=fun h t=>w h k t-w h n t+P h t+S h t+A h k n t+tail h t
  let r:=fun t=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i t) n k
  let C:=fun h m j t=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ h m i t x • u h j t x)
  let W:=fun h t=>C h k k t-C h n n t+
    (∑j∈(Finset.range n).erase k,(C h k j t-C h n j t))-C h n k t+C h k n t+
      ∑j∈Finset.Ico (n+1) (N h+1),(C h k j t-C h n j t)
  have hData:=HierarchyAlignedMeanEndpointEquationC1.source_data hT hTH hkn hnN ε
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hCS hμ
  intro t ht
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N h):HasDerivAt (c h m) (v h m t) t:=by
    exact ((hData.1 t ht).2.1 h m hm).differentiableAt.hasDerivAt
  have hPartition (h:Fin 2):v h k t-v h n t=D h t:=
    partition (u h · t) (fun m i=>b h m i t) (fun m=>v h m t) hkn (hnN h)
  have hW (h:Fin 2):W h t=D h t:=by
    have hh:=((hMean h k (hkn.le.trans (hnN h))).sub (hMean h n (hnN h))).unique
      ((hData.1 t ht).2.2.1 h)
    exact hh.symm.trans (hPartition h)
  have hPhysical:HasDerivAt r ((Scales.R L k)⁻¹ • (D 0 t-D 1 t)) t:=by
    have hh:HasDerivAt r ((Scales.R L k)⁻¹ • (W 0 t-W 1 t)) t:=
      (hData.1 t ht).2.2.2
    rwa [hW 0,hW 1] at hh
  refine ⟨(hData.1 t ht).1,hMean,hPartition,hPhysical,?_⟩
  have hTime:Scales.tau q L n*(t/Scales.tau q L n)=t:=
    mul_div_cancel₀ t (Scales.tau_pos q L n).ne'
  have hh:=hData.2 (t/Scales.tau q L n) (by rwa [hTime])
  change HasDerivAt (fun s=>r (Scales.tau q L n*s))
    ((Scales.tau q L n/Scales.R L k) •
      (W 0 (Scales.tau q L n*(t/Scales.tau q L n))-W 1 (Scales.tau q L n*(t/Scales.tau q L n))))
    (t/Scales.tau q L n) at hh
  simpa only [hTime,hW 0,hW 1] using hh

end EulerLean.Patch.HierarchyAlignedCenterPartitionC1
