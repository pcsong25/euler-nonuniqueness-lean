import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.CentroidAveragingError
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual arithmetic mean equation with finite source averages

Source printed50, before (5.16). Original canonical transport gives true
interior centroid jets. Genuine weighted source rows precede every
Bochner finite sum. The resulting mean velocity uses ALL signed source
configurations through the ORIGINAL cutoff and the UNSIGNED mean.
No centroid law, endpoint jet, field identification or phase is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceMeanEquationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex
open scoped ENNReal Topology

theorem at_time {T q L:ℝ} (hT:0<T) {N:ℕ} (ε:Fin 4→ℝ)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn T (μ m i) (μ₀ m i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hCS:∀m≤N,∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀m≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
    let u:=fun j=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ m i t) j
    let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
    let C:=fun m j=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ m i t x • u j x)
    (∀m≤N,∀i,∀j≤N,Integrable (fun x:Plane=>μ m i t x • u j x) volume) ∧
    ∀m≤N,HasDerivAt (c m) (∑j∈Finset.range (N+1),C m j) t:=by
  dsimp only
  classical
  let u:=fun j=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ m i t) j
  let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hNow1 (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (h1 m hm i) t htC).1
  have hNowTop (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (hTop m hm i) t htC).1
  have hPair (m:ℕ) (hm:m≤N) (i:Fin 4) (j:ℕ) (hj:j≤N) (l:Fin 4):
      Integrable (fun x:Plane=>μ m i t x • canonicalVelocity (μ j l t) x) volume:=
    (CentroidAveragingError.pairAverage_fubini (hNow1 m hm i) (hNowTop m hm i) (hNow1 j hj l)).2.1
  have hRows (m:ℕ) (hm:m≤N) (i:Fin 4) (j:ℕ) (hj:j≤N):
      Integrable (fun x:Plane=>μ m i t x • u j x) volume:=by
    have hh:=integrable_finsetSum Finset.univ (fun l _=>(hPair m hm i j hj l).smul (Scales.Gamma q L j*ε l))
    convert! hh using 1
    funext x
    simp only [u,HierarchyVelocitySplitting.configuration,Finset.smul_sum,Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact smul_comm _ _ _
  have hVel (x:Plane):canonicalVelocity (Ω t) x=∑j∈Finset.range (N+1),u j x:=
    (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
      h1 hTop t htC x).2.2.2.2
  have hRate (m:ℕ) (hm:m≤N) (i:Fin 4):
      (∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)=
        ∑j∈Finset.range (N+1),∫x:Plane,μ m i t x • u j x:=by
    simp_rw [hVel,Finset.smul_sum]
    exact integral_finsetSum _ (fun j hj=>hRows m hm i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  refine ⟨hRows,?_⟩
  intro m hm
  have hJet (i:Fin 4):HasDerivAt (centroid (μ m i))
      (∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x) t:=
    (CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr m hm i)
      (memLp_one_iff_integrable.mp (h1 m hm i)) (hCS m hm i) (hμ m hm i)).2.2.2.1 t ht
  have hMean:HasDerivAt (c m) (SourceRigidResidual.mean
      (fun i=>∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)) t:=by
    have he (v:Plane):v/4=(1/4:ℝ) • v:=by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    simp_rw [he]
    exact HasDerivAt.const_smul (1/4:ℝ) ((((hJet 0).add (hJet 1)).add (hJet 2)).add (hJet 3))
  have hSum:SourceRigidResidual.mean (fun i=>∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)=
      ∑j∈Finset.range (N+1),SourceRigidResidual.mean (fun i=>∫x:Plane,μ m i t x • u j x):=by
    simp_rw [hRate m hm]
    simp only [SourceRigidResidual.mean,Vortex.centroid]
    rw [←Finset.sum_div]
    simp only [Finset.sum_add_distrib]
  rw [hSum] at hMean
  exact hMean

end EulerLean.Patch.HierarchySourceMeanEquationC1
