import EulerLean.Patch.HierarchySourceConcentrationC1
import EulerLean.Patch.SourcePhysicalConcentrationScaling
import EulerLean.Patch.SourceEssentialSupport

/-!
# Actual physical concentration and strict provisional variance improvement

Source PDF pp.23--24,34--35. This thin composition consumes the proved
OUTPUT-only Concentration from HierarchySourceConcentrationC1, rather
than duplicating its one-L/constant/history signature. It is not a new
PDE certificate or an assumption for the main theorem; its caller first
uses that actual producer on the same stopped history.

At EVERY original physical time t, s=t/tau_n is proved to lie in the
actual normalized interval and tin+tau_n*s=t with tin=0. The normalized
nonnegative deficit isolates the variance bound. SAME original transport
and honest finite carrier then give true physical first/variance24 L1
and actual raw-centroid identification BEFORE back-transfer of bounds.
The correct M24 factor is d_n^24*(eta_n*(1+t/tau_n))^8, not a_n^24.

Actual normalized strict small radius puts the physical CLOSED improved
carrier inside the TRUE OPEN r*d_n ball. Genuine density-measure support
and AE vanishing are both returned. All four variances sum to at most
4*C*a_n^2, strictly below the provisional 8*C*a_n^2 using C>=1 and a_n>0.
No history, future comparison, phase, crossing, restart or age reset is
constructed. Zero physical duration is allowed whenever the upstream
output is available; no endpoint time derivative is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyPhysicalConcentrationC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 CanonicalSpatialRescaling
open scoped ENNReal

theorem bounds {T q L C r : ℝ} (hC : 1≤C) (n : ℕ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 4 → Plane → ℝ)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ i x)
    (b : ℝ → Plane) (R : ℝ)
    (hCarrier : ∀ t∈Icc (0:ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (b t) R → μ i t x=0) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
    let un:=velocity 0 τ d u
    HierarchySourceConcentrationC1.Concentration η r C S ν un →
    (∀ t∈Icc (0:ℝ) T, ∀ i,
      Integrable (fun x:Plane=>μ i t x • x) volume ∧
      center (μ i t)=d • centers ν i (t/τ) ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^2) volume ∧
      0≤variance (μ i t) ∧ variance (μ i t)≤C*(Scales.a q L n)^2 ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^24) volume ∧
      0≤(∫ x:Plane,μ i t x*‖x-center (μ i t)‖^24) ∧
      (∫ x:Plane,μ i t x*‖x-center (μ i t)‖^24)≤C*d^24*(η*(1+t/τ))^8 ∧
      (∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (center (μ i t)) (d*C*SupportScale.polynomialRadius η (t/τ)) → μ i t x=0) ∧
      SourceEssentialSupport.essentialSupport (μ i t)⊆Metric.ball (center (μ i t)) (r*d) ∧
      ∀ᵐ x ∂(volume : Measure Plane), x∉Metric.ball (center (μ i t)) (r*d) → μ i t x=0) ∧
    ∀ t∈Icc (0:ℝ) T,
      (∑ i:Fin 4,variance (μ i t))≤4*C*(Scales.a q L n)^2 ∧
      (∑ i:Fin 4,variance (μ i t))<8*C*(Scales.a q L n)^2 := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
  let un:=velocity 0 τ d u
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  intro hConcentration
  have hRows (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4) :
      Integrable (fun x:Plane=>μ i t x • x) volume ∧
      center (μ i t)=d • centers ν i (t/τ) ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^2) volume ∧
      0≤variance (μ i t) ∧ variance (μ i t)≤C*(Scales.a q L n)^2 ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^24) volume ∧
      0≤(∫ x:Plane,μ i t x*‖x-center (μ i t)‖^24) ∧
      (∫ x:Plane,μ i t x*‖x-center (μ i t)‖^24)≤C*d^24*(η*(1+t/τ))^8 ∧
      (∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (center (μ i t)) (d*C*SupportScale.polynomialRadius η (t/τ)) → μ i t x=0) ∧
      SourceEssentialSupport.essentialSupport (μ i t)⊆Metric.ball (center (μ i t)) (r*d) ∧
      ∀ᵐ x ∂(volume : Measure Plane), x∉Metric.ball (center (μ i t)) (r*d) → μ i t x=0 := by
    let s:=t/τ
    have hs : s∈Icc (0:ℝ) S:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime : time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hν : ν i s=density d 1 (μ i t):=by
      dsimp only [ν,SourceNormalizationExteriorC1.components]
      rw [hTime]
    have hνFull : SourceNormalizationExteriorC1.components 0 (Scales.tau q L n)
        (Scales.d q L n) μ i s=density d 1 (μ i t):=hν
    have hN:=hConcentration.1 s hs i
    simp only [ClusterCorrectedTransport.centers] at hN
    rw [hνFull] at hN
    obtain ⟨_,hD0,hVD,_,_,hM,hSupp,hPoly,hSmall⟩:=hN
    have hVar : variance (density d 1 (μ i t))≤C*η^2:=by linarith only [hD0,hVD]
    have hPhysical:=SourcePhysicalConcentrationScaling.at_time
      (tin:=0) (τ:=τ) (s:=s) hd hflow (htr i) (h1 i) (hTop i) (hpos i)
      (by rw [hTime];exact ht) (b:=b t) (R:=R)
      (by rw [hTime];exact hCarrier t ht i) C η s
      (by simpa only [hTime] using hVar) (by simpa only [hTime] using hM)
      (by simpa only [hTime] using hSupp)
    rw [hTime] at hPhysical
    obtain ⟨hFirst,hCenter,hVI,hV0,hVB,hMI,hM0,hMB,hClosed⟩:=hPhysical
    have hRadius : d*C*SupportScale.polynomialRadius η s<r*d:=by
      have hh:=mul_lt_mul_of_pos_left (hPoly.trans_lt hSmall) hd
      simpa only [mul_assoc,mul_comm r d] using hh
    have hBall : Metric.closedBall (center (μ i t)) (d*C*SupportScale.polynomialRadius η s)⊆
        Metric.ball (center (μ i t)) (r*d):=by
      intro x hx
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hRadius)
    have hCurrentTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t ht).1
    have hEssential : SourceEssentialSupport.essentialSupport (μ i t)⊆Metric.ball (center (μ i t)) (r*d):=
      (SourceEssentialSupport.support_subset_closed hCurrentTop.aestronglyMeasurable
        Metric.isClosed_closedBall hClosed).trans hBall
    refine ⟨hFirst,?_,hVI,hV0,?_,hMI,hM0,hMB,hClosed,hEssential,?_⟩
    · change center (μ i t)=d • center (ν i s)
      rw [hν]
      exact hCenter
    · simpa only [Scales.a] using hVB
    · filter_upwards [hClosed] with x hx hOut
      exact hx (fun hin=>hOut (hBall hin))
  refine ⟨hRows,?_⟩
  intro t ht
  have hSum : (∑ i:Fin 4,variance (μ i t))≤4*C*(Scales.a q L n)^2:=by
    calc
      _≤∑ _i:Fin 4,C*(Scales.a q L n)^2:=
        Finset.sum_le_sum (fun i _=>(hRows t ht i).2.2.2.2.1)
      _=4*C*(Scales.a q L n)^2:=by simp [mul_assoc]
  have hPositive : 0<C*(Scales.a q L n)^2:=
    mul_pos ((by norm_num : (0:ℝ)<1).trans_le hC) (sq_pos_of_pos (Scales.a_pos q L n))
  exact ⟨hSum,hSum.trans_lt (by nlinarith only [hPositive])⟩

end EulerLean.Patch.HierarchyPhysicalConcentrationC1
