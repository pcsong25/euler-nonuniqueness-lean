import EulerLean.Patch.MaterialClosedDiskForcing
import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.TransportedCentroidContinuity

/-!
# One global physical exterior and original forcing regularity

Source PDF26/86--87. The legitimate provisional own-centroid carrier and
the SAME original RLF/transport derive actual centroid continuity and
first-moment integrability. Continuous compact tube geometry constructs
ONE compact smooth exterior stream before any local analytic profile is
chosen. It matches the original exterior on the closed half-radius tube.

Actual disk-forcing coefficients are continuous in both physical and
fast time. Genuine order1 summability and the sharp 4*Cd*A*eta^2 bound
hold at EVERY closed time and every sigma<=1/4, including the boundary
strip. No graph, contour ODE, centroid path, stream, forcing continuity,
current norm or endpoint forcing membership is supplied as an oracle.
-/

noncomputable section
namespace EulerLean.Patch.MaterialGlobalForcing
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open scoped Topology

theorem exists_data {η T R Rtag A:ℝ} (hT:0<T) (hη:0<η) (hR:0<R)
    (hRtag:0≤Rtag) (hηR:η≤R/4)
    {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn (η^2*T) μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hCarrier:∀τ∈Icc (0:ℝ) (η^2*T),∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ τ) Rtag→μ τ x=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.closedBall
      (MaterialDiskForcingTime.firstMoment μ τ) R,(τ,x)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A):
    (∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume) ∧
    ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) (η^2*T)) ∧
    ∃(Pe:ℝ×Plane→ℝ) (N:Set (ℝ×Plane)),
      ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N⊆U ∧
      (∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.closedBall
        (MaterialDiskForcingTime.firstMoment μ τ) (R/2),(τ,x)∈N) ∧
      EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N ∧
      (∀m:ℤ,ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T)) ∧
      (∀m:ℤ,ContinuousOn (fun τ=>MaterialDiskForcingTime.forcing η V μ (τ/η^2) m)
        (Icc (0:ℝ) (η^2*T))) ∧
      ∀σ≤1/4,∀s∈Icc (0:ℝ) T,
        Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ s m‖) ∧
        wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ s)≤
          (4*DiskForcingCoefficients.boundConstant)*A*η^2:=by
  have hb:ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) (η^2*T)):=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid hRtag hflow htransport h1 hTop hmass hCarrier)
  have hFirst (τ:ℝ) (hτ:τ∈Icc (0:ℝ) (η^2*T)):
      Integrable (fun x:Plane=>μ τ x • x) volume:=
    CenteredDensityEstimate.integrable_weighted
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport hTop τ hτ).1
      (hCarrier τ hτ) continuousOn_id
  let b:Unit→ℝ→Plane:=fun _=>MaterialDiskForcingTime.firstMoment μ
  have hSep:∀τ∈Icc (0:ℝ) (η^2*T),∀i j:Unit,i≠j→16*R≤‖b i τ-b j τ‖:=by
    intro τ hτ i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hTube':ClusterSupportTube.tube b (η^2*T) (2*(R/2))⊆U:=by
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    have hh:=(ClusterSupportTube.mem_componentTube_iff b i (η^2*T) (2*(R/2)) p).mp hi
    exact hTube p.1 hh.1 p.2 (by simpa only [b,show 2*(R/2)=R by ring] using hh.2)
  obtain ⟨Pe,W,N,hPe,hCS,hW,_,_,_,_,hN,hTN,hNU,hEq,_,_,_⟩:=
    ContinuousCompactExteriorExtension.exists_compact_exterior (mul_nonneg (sq_nonneg η) hT.le)
      (by positivity:0<R/2) (by positivity:0<16*R) (by linarith:R/2≤16*R/16)
      (fun _:Unit=>hb) hSep hU hV hDiv hTube'
  have hMatch:∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.closedBall
      (MaterialDiskForcingTime.firstMoment μ τ) (R/2),(τ,x)∈N:=by
    intro τ hτ x hx
    exact hTN (ClusterSupportTube.mem_tube b () hτ hx)
  let c:ℝ→Plane:=fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)
  have hc:ContinuousOn c (Icc 0 T):=hb.comp
    (continuous_const.mul continuous_id).continuousOn (fun s hs=>
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩)
  have hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2):=by
    intro τ hτ
    exact ⟨hFirst τ hτ,by dsimp only [c];rw [mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne') ]⟩
  have he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x:=by
    intro s hs x hx
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    have hx':x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (R/2):=
      Metric.closedBall_subset_closedBall (by linarith:2*η≤R/2) hx
    rw [←hW]
    exact hEq (hMatch _ ht x hx')
  have hForce:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hPhysical (m:ℤ):ContinuousOn (fun τ=>MaterialDiskForcingTime.forcing η V μ (τ/η^2) m)
      (Icc (0:ℝ) (η^2*T)):=
    (hForce m).comp (continuous_id.div_const (η^2)).continuousOn (fun τ hτ=>
      ⟨div_nonneg hτ.1 (sq_nonneg η),(div_le_iff₀ (sq_pos_of_pos hη)).mpr
        (by simpa only [mul_comm] using hτ.2)⟩)
  refine ⟨hFirst,hb,Pe,N,hPe,hCS,hN,hNU,hMatch,?_,hForce,hPhysical,?_⟩
  · simpa only [hW] using hEq
  · intro σ hσ
    exact MaterialClosedDiskForcing.forcing_bound hT hη hc hMoment hPe he hU hV
      (fun p hp=>by rw [PlanarDivCurl.divergenceMap_apply];exact hDiv p hp)
      hCurl hR hηR (fun τ hτ z hz=>hTube τ (Ioo_subset_Icc_self hτ) ( _+z)
        (by simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,
          sub_zero,dist_zero_right] using hz)) hA hσ

end EulerLean.Patch.MaterialGlobalForcing
