import EulerLean.Patch.IntervalLocalInteriorParameterScalarTransport
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Foundation.LocalL1MomentContinuity
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.MovingMatchingCenteredPotentialC1

/-!
# Original local moments of the literal matching potential difference

For the SAME original physical flow and density, the tested scalar is
D((t,b),x)=P(t,x)-P(t,b), and the original parameter path is
(t,actual raw centroid). Actual transport derives centroid AC and strong
L1 of the current density. A genuine compact image tube and original P C0
give every closed weighted L1 row and closed moment C0 independently of
any time-rate budget. The original moving matching field derives D C1
near every compact INTERIOR active tube; actual local transport then
gives rate L1, moment AC and AE actual jets there.

No prescribed-stream time jet, spatial-gradient C0, finite point family,
separation, supplied cylinder/tube, desired moment law or global rate L1
is assumed. The scalar, raw centroid, original clock, maps and density
are unchanged. This is qualitative local calculus for PDF(7.3)--(7.4),
not an energy-rate estimate, concentration or stopped-regime producer.
-/

noncomputable section
namespace EulerLean.Patch.IntervalMatchingPotentialMomentLocal
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem moment_transport_local {T : ℝ} (hT : 0<T)
    {u X Y : ℝ→Plane→Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ→Plane→ℝ} {μ₀ : Plane→ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {M : ℝ} (hM : 0≤M) (hspeed : ∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤M)
    {R r : ℝ} (hr : 0<r) (hRr : R<r)
    (hs : ∀t∈Icc (0:ℝ) T,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid μ t) R→μ t x=0)
    {P : ℝ×Plane→ℝ} (hP : Continuous P)
    (hPSlice : ∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>P (t,x)))
    {V : ℝ×Plane→Plane}
    (hV : ContDiffOn ℝ 1 V {p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧
      p.2∈Metric.ball (centroid μ p.1) r})
    (hSlice : ∀t∈Ioo (0:ℝ) T,ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x))
      (Metric.ball (centroid μ t) r))
    (hdiv : ∀t∈Ioo (0:ℝ) T,∀x∈Metric.ball (centroid μ t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0)
    (hmatch : ∀p:ℝ×Plane,p.1∈Ioo (0:ℝ) T→p.2∈Metric.ball (centroid μ p.1) r→
      StreamTestDerivatives.streamTest P p=V p) :
    let c:=centroid μ
    let α:=fun t:ℝ=>(t,c t)
    let D:=fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1
    AbsolutelyContinuousOnInterval c 0 T ∧
      ContinuousOn (ParameterScalarTransport.moment D α μ) (Icc (0:ℝ) T) ∧
      (∀t∈Icc (0:ℝ) T,Integrable (fun x:Plane=>μ t x*D (α t,x)) volume) ∧
      ∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→
        Integrable (ParameterScalarTransport.rate D α μ u) ((volume:Measure ℝ).restrict (Icc a b)) ∧
        AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment D α μ) a b ∧
        ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),
          HasDerivAt (ParameterScalarTransport.moment D α μ) (ParameterScalarTransport.rate D α μ u t) t := by
  let c:=centroid μ
  let α:=fun t:ℝ=>(t,c t)
  let D:=fun p:(ℝ×Plane)×Plane=>P (p.1.1,p.2)-P p.1
  have hcAC : AbsolutelyContinuousOnInterval c 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow htransport hμ₀ hc hμ hu hM hspeed).2.1
  have hαAC : AbsolutelyContinuousOnInterval α 0 T :=
    absolutelyContinuousOnInterval_prodMk
      ((contDiff_id:ContDiff ℝ 1 (id:ℝ→ℝ)).contDiffOn.absolutelyContinuousOnInterval) hcAC
  have hcC : ContinuousOn c (Icc (0:ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hcAC.continuousOn
  let F:=fun p:ℝ×Plane=>((p.1,c p.1),c p.1+p.2)
  let K₀:=F '' (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:Plane) R)
  have hcCF : ContinuousOn (fun p:ℝ×Plane=>c p.1)
      (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:Plane) R) :=
    hcC.comp continuousOn_fst (fun _ hp=>hp.1)
  have hKF : ContinuousOn F (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:Plane) R) :=
    (continuousOn_fst.prodMk hcCF).prodMk (hcCF.add continuousOn_snd)
  have hK₀ : IsCompact K₀ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) R)).image_of_continuousOn hKF
  have hTube (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      ∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K₀ := by
    filter_upwards [hs t ht] with x hx
    intro hn
    have hxin : x∈Metric.closedBall (c t) R := by_contra fun hout=>hn (hx hout)
    refine ⟨(t,x-c t),⟨ht,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hxin
    · dsimp only [F,α]
      simp only [add_sub_cancel]
  have hDC : Continuous D :=
    (hP.comp (continuous_fst.fst.prodMk continuous_snd)).sub (hP.comp continuous_fst)
  have hm1 : MemLp μ₀ 1 volume := memLp_one_iff_integrable.mpr hμ₀
  let m1 (t:Icc (0:ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport hm1 t t.property).1
  have hL1C : Continuous (fun t:Icc (0:ℝ) T=>(m1 t).toLp (μ t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htransport hm1
  have hαC : Continuous (fun t:Icc (0:ℝ) T=>α t) :=
    continuousOn_iff_continuous_domRestrict.mp (hαAC.continuousOn.mono Icc_subset_uIcc)
  have hMoment:=LocalL1MomentContinuity.continuous_moment hK₀ hDC.continuousOn
    (fun t:Icc (0:ℝ) T=>α t) hαC (fun t:Icc (0:ℝ) T=>μ t) m1 hL1C
    (fun t=>hTube t t.property)
  let U:={p:ℝ×Plane|p.1∈Ioo (0:ℝ) T ∧ p.2∈Metric.ball (c p.1) r}
  let S:={p:(ℝ×Plane)×Plane|p.1∈U ∧ (p.1.1,p.2)∈U}
  have hDist : ContinuousOn (fun p:ℝ×Plane=>dist p.2 (c p.1)) (Ioo (0:ℝ) T ×ˢ univ) :=
    continuous_dist.comp_continuousOn (continuousOn_snd.prodMk
      ((hcC.mono Ioo_subset_Icc_self).comp continuousOn_fst (fun _ hp=>hp.1)))
  have hU : IsOpen U := by
    have hh:=hDist.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio:IsOpen (Iio r))
    convert! hh using 1
    ext p
    simp only [U,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_univ,and_true,mem_preimage,mem_Iio,Metric.mem_ball]
  have hS : IsOpen S := (hU.preimage continuous_fst).inter
    (hU.preimage (continuous_fst.fst.prodMk continuous_snd))
  have hD1 : ContDiffOn ℝ 1 D S :=
    (MovingMatchingCenteredPotentialC1.contDiffOn_differences hU hV hSlice hdiv
      (fun t _=>(hPSlice t).differentiable (by simp) |>.differentiableOn) hmatch).1
  refine ⟨hcAC,continuousOn_iff_continuous_domRestrict.mpr hMoment.2,
    fun t ht=>hMoment.1 ⟨t,ht⟩,?_⟩
  intro a ha b hb hab
  let K:=K₀ ∩ {p:(ℝ×Plane)×Plane|p.1.1∈Icc a b}
  have hK : IsCompact K := hK₀.inter_right (isClosed_Icc.preimage continuous_fst.fst)
  have hKS : K⊆S := by
    rintro p ⟨⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩,htime⟩
    change t∈Icc a b at htime
    have htI : t∈Ioo (0:ℝ) T := ⟨ha.1.trans_le htime.1,htime.2.trans_lt hb.2⟩
    have hzn : ‖z‖≤R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    refine ⟨⟨htI,Metric.mem_ball_self hr⟩,htI,?_⟩
    change dist (c t+z) (c t)<r
    simpa only [dist_eq_norm,add_sub_cancel_left] using hzn.trans_lt hRr
  have hKT (t:ℝ) (ht:t∈Icc a b) :
      ∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K := by
    have ht0 : t∈Icc (0:ℝ) T := ⟨ha.1.le.trans ht.1,ht.2.trans hb.2.le⟩
    filter_upwards [hTube t ht0] with x hx
    exact fun hn=>⟨hx hn,ht⟩
  have hh:=IntervalLocalInteriorParameterScalarTransport.moment_transport_interior
    hT ha hb hab hK hS hKS hD1 hαAC hflow htransport hμ₀ hc hμ hu hM hspeed hK₀ hTube hKT
  exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2⟩

end EulerLean.Patch.IntervalMatchingPotentialMomentLocal
