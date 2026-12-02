import EulerLean.Patch.WienerAdmissibleEvolutionC1
import EulerLean.Patch.WienerGlobalPhysicalComparisonC0

/-!
# Same original admissible graphs under C0 exterior comparison

Source PDF p.27 (3.17), pp.87--88. Honest upstream admissibility and the
original RLFs construct genuine global paths. Intrinsic coefficient
identity identifies the SUPPLIED states with these paths before actual
closed continuity, interior C1 and ORIGINAL coefficient jets transfer.
No path, derivative, cap or comparison conclusion is assumed.

Closed V continuity, spatially smooth open receiving balls and actual
spatial Jacobian C0 on the FULL CLOSED moving tubes replace temporal
infinity. The exact old Delta uses the SAME FULL radius R throughout;
only static harmonic estimates use the closed R/2 ball INSIDE the smooth
open R ball. The existing stronger eta guard derives eta<=R/8. No norm
is weakened or shrunk. Actual first integrability and centroid identities
precede the physical-clock change, integral, Dini and Gronwall bounds.

No U/V/G time-C1, endpoint material jet, forcing derivative, derivative
of Delta, future local strip law or energy oracle is input. Original
fields, tags, supplied graphs, strength and eta-squared clock remain.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleComparisonC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem comparison {H η ε κ Λ J Q₀ L R A eStop:ℝ}
    (hH:0<H) (hη:0<η) (hη1:η≤1) (hε:ε^2=1) (hκ:0<κ) (hκmax:κ≤1/4)
    (hΛ:0≤Λ) (hTime:Λ*H≤κ/4) (hR:0<R) (hA:0≤A) (hJ:0≤J)
    (hStop:0<eStop) (hStopCap:eStop≤min ((R/32)/64) (1/1024:ℝ))
    (hInitial:J*η^2≤eStop/8) (hηR:η≤(R/32)/16)
    (hAbs:(3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant A J (κ/2)≤Λ)
    {u X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀i,Flow.IsInvertibleRegularLagrangianFlowOn H (u i) (X i) (Y i))
    {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
    (htransport:∀i,Flow.ExactTransportOn H (μ i) (μ₀ i) (X i))
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    (hμ:∀i,AEMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {V:Fin 2→ℝ→Plane→Plane}
    (hVC:∀i,ContinuousOn (Function.uncurry (V i)) (Icc (0:ℝ) H ×ˢ univ))
    (hSlice:∀i,∀t∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V i t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R))
    (hJac:∀i,ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V i p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧
        p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) p.1) R})
    (hDiv:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      LinearMap.trace ℝ Plane (fderiv ℝ (V i t) x).toLinearMap=0)
    (hCurl:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      PlanarConvection.curlMap (fderiv ℝ (V i t) x)=0)
    (hBound:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      ‖fderiv ℝ (V i t) x‖≤A)
    (hfield:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      u i t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε (μ i) t) x+V i t x)
    (hAd:∀i,∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (G:Fin 2→ℝ→E)
    (hModes:∀i,∀s∈Icc (0:ℝ) (H/η^2),coefficients (weight (κ/4) 1) (G i s)=
      WienerIntrinsicProfile.modes η (μ i (η^2*s))):
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    let D:=fun t=>wienerNorm (κ-Λ*t-κ/2) 1
      (coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)))
    let C:=WienerDifferenceRadiusBounds.boundConstant A J (κ/2)
    ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
      ContinuousOn D (Icc 0 H) ∧
      (∀a∈Icc (0:ℝ) H,∀b∈Icc a H,D b≤D a+C*(∫s in a..b,D s+Δ s)) ∧
      (∀t∈Ico (0:ℝ) H,∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,(D (t+h)-D t)/h≤C*(D t+Δ t)+e) ∧
      (∀t∈Icc (0:ℝ) H,D t≤(D 0+C*(∫s in 0..t,Δ s))*Real.exp (C*t)) ∧
      (G 0 0=G 1 0→∀t∈Icc (0:ℝ) H,D t≤C*(∫s in 0..t,Δ s)*Real.exp (C*t)):=by
  classical
  let T:=H/η^2
  have hηsq:0<η^2:=sq_pos_of_pos hη
  have hT:0<T:=div_pos hH hηsq
  have hρ:0<κ/4:=by positivity
  have hrk:κ/4<κ/2:=by linarith only [hκ]
  have hεne:ε≠0:=by intro he;norm_num [he] at hε
  have hRange:∀t∈Icc (0:ℝ) H,κ/2≤κ-Λ*t:=by
    intro t ht
    have hh:=mul_le_mul_of_nonneg_left ht.2 hΛ
    linarith only [hh,hTime,hκ]
  have hPaths (i:Fin 2):=WienerAdmissibleEvolutionC1.exists_path hH.le hη hεne hκmax hΛ
    hρ hrk hR hA hStop hStopCap hInitial hηR
    (hflow i) (htransport i) (h1 i) (hTop i) (hmass i) (hμ i)
    (hVC i) (hSlice i)
    ((hJac i).mono (fun p hp=>⟨hp.1,Metric.ball_subset_closedBall hp.2⟩))
    (hDiv i) (hCurl i) (hBound i) (hfield i) hRange (hAd i)
  choose f hf hfD hb hbD hGood hJet hZero using hPaths
  have hEq (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):G i s=f i s:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos (κ/4) 1)
    rw [hModes i s hs,(hGood i s hs).2.2.2.2.1]
  have hGC (i:Fin 2):ContinuousOn (G i) (Icc 0 T):=
    (hf i).continuousOn.congr (fun s hs=>hEq i s hs)
  have hGD (i:Fin 2):ContDiffOn ℝ 1 (G i) (Ioo 0 T):=
    (hfD i).congr (fun s hs=>hEq i s (Ioo_subset_Icc_self hs))
  have hGoodG (i:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) T):=
    (hEq i s hs) ▸ hGood i s hs
  have hODE:∀i,∀s∈Ioo (0:ℝ) T,∀m:ℤ,
      HasDerivAt (fun z=>coefficients (weight (κ/4) 1) (G i z) m)
        (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight (κ/4) 1) (G i s)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (G i s) m+
          WienerSourceNormalRate.forcing hρ.le η (V i (η^2*s))
            (MaterialDiskForcingTime.firstMoment (μ i) (η^2*s)) (G i s) m else 0) s:=by
    intro i s hs m
    have he:(fun z=>coefficients (weight (κ/4) 1) (G i z) m)=ᶠ[𝓝 s]
        (fun z=>coefficients (weight (κ/4) 1) (f i z) m):=by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
      exact congrArg (fun x:E=>coefficients (weight (κ/4) 1) x m) (hEq i z (Ioo_subset_Icc_self hz))
    have hd:=((hJet i s hs).2 m).congr_of_eventuallyEq he
    rw [←hEq i s (Ioo_subset_Icc_self hs)] at hd
    exact hd
  let c:Fin 2→ℝ→Plane:=fun i s=>MaterialDiskForcingTime.firstMoment (μ i) (η^2*s)
  have hClock (t:ℝ):η^2*(t/η^2)=t:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hEnd:η^2*T=H:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hMoment:∀i,∀t∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ i t x • x) volume ∧
      MaterialDiskForcingTime.firstMoment (μ i) t=c i (t/η^2):=by
    intro i t ht
    have hs:t/η^2∈Icc (0:ℝ) T:=⟨div_nonneg ht.1 hηsq.le,(div_le_iff₀ hηsq).mpr (by simpa only [mul_comm] using ht.2)⟩
    have hi:=(hGood i (t/η^2) hs).2.2.2.2.2.1
    rw [hClock] at hi
    exact ⟨hi,by dsimp only [c];rw [hClock]⟩
  have hSmall:J*η^2≤1/64:=by
    have hh:=hStopCap.trans (min_le_right _ _)
    linarith only [hInitial,hh]
  have hrange:∀s∈Icc (0:ℝ) T,
      0≤κ-(Λ*η^2)*s-κ/2 ∧ κ/4≤κ-(Λ*η^2)*s ∧ κ-(Λ*η^2)*s≤1/4:=by
    intro s hs
    have ht:η^2*s∈Icc (0:ℝ) H:=⟨mul_nonneg hηsq.le hs.1,
      by nlinarith only [(le_div_iff₀ hηsq).mp hs.2]⟩
    have hh:=hRange _ ht
    have hnon:=mul_nonneg hΛ ht.1
    constructor
    · nlinarith only [hh]
    · constructor <;> nlinarith only [hh,hκ,hnon,hκmax]
  have hMapDiv:∀i,∀τ∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) τ) R,
      PlanarDivCurl.divergenceMap (fderiv ℝ (V i τ) x)=0:=by
    intro i τ hτ x hx
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv i τ hτ x hx
  have hResult:=WienerGlobalPhysicalComparisonC0.comparison hρ (by linarith only [hκmax,hκ]:κ/4≤1/4)
    hη hη1 hε hT hR (by linarith only [hηR,hR]:η≤R/8) hA hJ (by positivity:0<κ/2) hΛ
    hGC hGD hb
    (fun i s hs=>(hGoodG i s hs).1)
    (fun i s hs=>(hGoodG i s hs).2.1)
    (fun i s hs=>(hGoodG i s hs).2.2.2.2.2.2.1)
    hMoment (by simpa only [hEnd] using hSlice) (by simpa only [hEnd] using hJac)
    (by simpa only [hEnd] using hMapDiv) (by simpa only [hEnd] using hCurl)
    (fun i τ hτ=>hBound i τ (Ioo_subset_Icc_self (by simpa only [hEnd] using hτ))) hODE hrange
    (fun i s hs=>(hGoodG i s hs).2.2.2.2.2.2.2.2.1)
    (fun i s hs=>(hGoodG i s hs).2.2.2.2.2.2.2.2.2)
    hSmall (by linarith only [hAbs])
  dsimp only at hResult ⊢
  simpa only [hEnd] using hResult

end EulerLean.Patch.WienerAdmissibleComparisonC1
