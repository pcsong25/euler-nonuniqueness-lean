import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Euler.IntervalContinuousFlow

/-!
# The actual pointwise reference with an initial L1-plus-Lq speed bound

Source PDF pp.28--32: the common translating reference starts at zero.
The original RLF transports the total vorticity, but its exceptional label
set need not contain zero. The EXISTING all-label continuous canonical
flow supplies the pointwise reference instead. Initial boundedness is used
only for qualitative continuous-flow construction and its Osgood modulus.

The quantitative speed and displacement below use ONLY q and the initial
L1-plus-Lq bound M. Thus one common M gives one common bound before all
finite cutoffs; no numerical initial height enters this bound. Conservation
of the actual finite Lq norms precedes its use. No original X(t,0) identity,
future Euler evolution, stopped carrier or reference ODE is assumed.
-/

noncomputable section
namespace EulerLean.Patch.TransportedCanonicalReference
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def reference (T : ℝ) (Ω : ℝ → Plane → ℝ) (t : ℝ) : Plane :=
  IntervalContinuousFlow.forward T (fun s => canonicalVelocity (Ω s)) t 0

theorem bounds {T q M : ℝ} (hT : 0 < T) (hq : 2 < q)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T Ω Ω₀ X)
    (h1 : MemLp Ω₀ 1 volume) (hTop : MemLp Ω₀ ⊤ volume)
    (hM : (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal q) volume).toReal ≤ M) :
    ContDiff ℝ 1 (reference T Ω) ∧ reference T Ω 0=0 ∧
      AbsolutelyContinuousOnInterval (reference T Ω) 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (reference T Ω) (canonicalVelocity (Ω t) (reference T Ω t)) t ∧
        ‖deriv (reference T Ω) t‖ ≤ (kernelConjugateConstant q+1)*M ∧
        ‖reference T Ω t‖ ≤ (kernelConjugateConstant q+1)*M*t := by
  have hQ : MemLp Ω₀ (ENNReal.ofReal q) volume :=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hTop (by linarith)
  obtain ⟨hu,U,hU,A,hA,C,hC,hRange,hs,hm⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
      (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
      (fun _ => htr) (fun _ => h1) (fun _ => hTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu hs hm
  have hRef : ContDiff ℝ 1 (reference T Ω) :=
    IntervalContinuousFlow.contDiff_forward (u := fun s => canonicalVelocity (Ω s))
      hT hU hA hC hRange.le hu hs hm 0
  have hRef0 : reference T Ω 0=0 :=
    IntervalContinuousFlow.forward_zero (u := fun s => canonicalVelocity (Ω s))
      hT hU hA hC hRange.le hu hs hm 0
  have hRefAC : AbsolutelyContinuousOnInterval (reference T Ω) 0 T :=
    hRef.contDiffOn.absolutelyContinuousOnInterval
  have hODE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivAt (reference T Ω) (canonicalVelocity (Ω t) (reference T Ω t)) t :=
    IntervalContinuousFlow.hasDerivAt_forward (u := fun s => canonicalVelocity (Ω s))
      hT hU hA hC hRange.le hu hs hm ht 0
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hSpeed0 : 0 ≤ (kernelConjugateConstant q+1)*M :=
    mul_nonneg (by linarith [kernelConjugateConstant_nonneg q]) hM0
  have hSpeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      ‖canonicalVelocity (Ω t) x‖ ≤ (kernelConjugateConstant q+1)*M := by
    have hc1 := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr h1 t ht
    have hcQ := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hQ t ht
    apply norm_canonicalVelocity_le_of_norms_le hq hc1.1 hcQ.1
    simpa only [hc1.2,hcQ.2] using hM
  refine ⟨hRef,hRef0,hRefAC,?_⟩
  intro t ht
  refine ⟨hODE t ht,?_,?_⟩
  · rw [(hODE t ht).deriv]
    exact hSpeed t ht _
  · have hAC : AbsolutelyContinuousOnInterval (reference T Ω) 0 t :=
      hRefAC.mono (by
        rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
        exact Icc_subset_Icc le_rfl ht.2)
    have hd : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt (reference T Ω) (canonicalVelocity (Ω s) (reference T Ω s)) s ∧
          ‖canonicalVelocity (Ω s) (reference T Ω s)‖ ≤ (kernelConjugateConstant q+1)*M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      exact ⟨hODE s hsT,hSpeed s hsT _⟩
    simpa only [hRef0,sub_zero] using Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 hSpeed0 hAC hd

end EulerLean.Patch.TransportedCanonicalReference
