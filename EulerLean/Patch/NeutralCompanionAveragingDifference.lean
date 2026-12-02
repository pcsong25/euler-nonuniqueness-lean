import EulerLean.Patch.ProbabilityCanonicalGradientRemainder
import EulerLean.Patch.NeutralPairPointField
import EulerLean.Patch.CanonicalFourTagPairErrorC1

/-!
# Actual companion averaging difference with inverse fourth-power decay

Source PDF42, observer and source averaging in(5.6). The LITERAL four
singular averaging errors remaining after mutual cancellation are bounded
without assuming equality of the two observers' covariances. ONE whole
convex receiver region contains BOTH doubled observer balls and has honest
clearance to BOTH actual companion centroids at EVERY point.

The actual neutral POINT field has Hessian6*pairLength/ell^4, giving both
original observer variances. The difference between each actual companion
canonical field and its centroid point kernel has a genuine derivative
bounded by88*originalSourceVariance/ell^4. Primary whole-region mean value
and the actual two unit-mass averages then cost the observer pair length
plus2r. This supplies the additional inverse power in the source error.

All actual singular products/rows and compact weighted integrals precede
Fubini, finite subtraction and unit-mass identities. No prescribed
averaging/Lipschitz/error law, covariance equality, current transport,
trajectory, phase, clock or outgoing growth certificate is an input.
This is the static first labelled pair; other pairs use the same result
by reindexing actual densities. Actual transported applications and full
stopped5.6/5.7 remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralCompanionAveragingDifference
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CentroidAveragingError
open CanonicalFourTagPairErrorC1
open scoped ENNReal Topology

private theorem average_near {μ:Plane→ℝ} {E:Plane→Plane} {b:Plane} {r M:ℝ}
    (hTop:MemLp μ ⊤ volume) (hpos:∀ᵐx∂(volume:Measure Plane),0≤μ x)
    (hmass:(∫x:Plane,μ x)=1)
    (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b r→μ x=0)
    (hC:ContinuousOn E (Metric.closedBall b r))
    (hBound:∀x∈Metric.closedBall b r,‖E x-E b‖≤M*r) :
    Integrable (fun x:Plane=>μ x • E x) volume ∧
    ‖(∫x:Plane,μ x • E x)-E b‖≤M*r := by
  have hμ:Integrable μ volume := by
    simpa only [smul_eq_mul,mul_one] using
      CenteredDensityEstimate.integrable_weighted hTop hs (f:=fun _=>(1:ℝ)) continuousOn_const
  have hE:=CenteredDensityEstimate.integrable_weighted hTop hs hC
  have hK:=hμ.smul_const (E b)
  have hEq:(∫x:Plane,μ x • (E x-E b))=(∫x:Plane,μ x • E x)-E b := by
    simp_rw [smul_sub]
    rw [integral_sub hE hK,integral_smul_const,hmass,one_smul]
  refine ⟨hE,?_⟩
  rw [←hEq]
  calc
    _≤∫x:Plane,(M*r)*μ x := by
      apply norm_integral_le_of_norm_le (hμ.const_mul (M*r))
      filter_upwards [hpos,hs] with x hx hsx
      by_cases hin:x∈Metric.closedBall b r
      · rw [norm_smul,Real.norm_of_nonneg hx]
        exact (mul_le_mul_of_nonneg_left (hBound x hin) hx).trans_eq (mul_comm _ _)
      · simp only [hsx hin,zero_smul,norm_zero,mul_zero,le_refl]
    _=M*r := by rw [integral_const_mul,hmass,mul_one]

theorem first_pair (ρ:Fin 4→Plane→ℝ)
    (h1:∀i,MemLp (ρ i) 1 volume) (hTop:∀i,MemLp (ρ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤ρ i x) (hmass:∀i,(∫x:Plane,ρ i x)=1)
    {r ell:ℝ} (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (center (ρ i)) r→ρ i x=0)
    {S:Set Plane} (hS:Convex ℝ S)
    (hObs:∀i:Fin 4,i=0∨i=2→Metric.closedBall (center (ρ i)) (2*r)⊆S)
    (hGap:∀x∈S,ell≤‖x-center (ρ 1)‖ ∧ ell≤‖x-center (ρ 3)‖) :
    ‖averagingError ρ 0 1-averagingError ρ 0 3-
      averagingError ρ 2 1+averagingError ρ 2 3‖≤
      ((6/ell^4)*‖center (ρ 1)-center (ρ 3)‖)*(variance (ρ 0)+variance (ρ 2))+
        ((88/ell^4)*(variance (ρ 1)+variance (ρ 3)))*(‖center (ρ 0)-center (ρ 2)‖+2*r) := by
  let c:=fun i:Fin 4=>center (ρ i)
  let m:Plane:=(c 1+c 3)/2
  let d:Plane:=c 1-c 3
  let P:=NeutralPairPointField.field m d
  let E:=fun x:Plane=>(canonicalVelocity (ρ 1) x-kernel (x-c 1))-
    (canonicalVelocity (ρ 3) x-kernel (x-c 3))
  let M:ℝ:=(88/ell^4)*(variance (ρ 1)+variance (ρ 3))
  let H:ℝ:=(6/ell^4)*‖d‖
  have hp:m+d/2=c 1 := by dsimp only [m,d];ring
  have hm:m-d/2=c 3 := by dsimp only [m,d];ring
  have hPdef (x:Plane):P x=kernel (x-c 1)-kernel (x-c 3) := by
    dsimp only [P,NeutralPairPointField.field]
    rw [hp,hm]
  have hClosed (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (c i) r→ρ i x=0 := by
    filter_upwards [hs i] with x hx
    exact fun hn=>hx (fun hb=>hn (Metric.ball_subset_closedBall hb))
  have hVar (i:Fin 4):0≤variance (ρ i):=
    integral_nonneg_of_ae ((hpos i).mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
  have hM:0≤M:=mul_nonneg (by positivity) (add_nonneg (hVar 1) (hVar 3))
  have hAt1 (x:Plane) (hx:x∈S):=ProbabilityCanonicalGradientRemainder.at_point
    (hTop 1) (hpos 1) (hmass 1) hr hell hfar (hClosed 1) x (hGap x hx).1
  have hAt3 (x:Plane) (hx:x∈S):=ProbabilityCanonicalGradientRemainder.at_point
    (hTop 3) (hpos 3) (hmass 3) hr hell hfar (hClosed 3) x (hGap x hx).2
  have hEC:ContinuousOn E S := by
    intro x hx
    exact (((hAt1 x hx).2.2.2.2.2.2.1.continuousAt).sub
      (hAt3 x hx).2.2.2.2.2.2.1.continuousAt).continuousWithinAt
  have hLip {x y:Plane} (hx:x∈S) (hy:y∈S):‖E x-E y‖≤M*‖x-y‖ := by
    have hA:=ProbabilityCanonicalGradientRemainder.difference (hTop 1) (hpos 1) (hmass 1)
      hr hell hfar (hClosed 1) hS (fun z hz=>(hGap z hz).1) hx hy
    have hB:=ProbabilityCanonicalGradientRemainder.difference (hTop 3) (hpos 3) (hmass 3)
      hr hell hfar (hClosed 3) hS (fun z hz=>(hGap z hz).2) hx hy
    have he:E x-E y=((canonicalVelocity (ρ 1) x-kernel (x-c 1))-
        (canonicalVelocity (ρ 1) y-kernel (y-c 1)))-
      ((canonicalVelocity (ρ 3) x-kernel (x-c 3))-
        (canonicalVelocity (ρ 3) y-kernel (y-c 3))) := by dsimp only [E];module
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hA hB).trans_eq (by dsimp only [M];ring))
  have hIn (i:Fin 4) (hi:i=0∨i=2):c i∈S :=
    hObs i hi (Metric.mem_closedBall_self (by positivity))
  have hNear (i:Fin 4) (hi:i=0∨i=2):
      Integrable (fun x:Plane=>ρ i x • E x) volume ∧
      ‖(∫x:Plane,ρ i x • E x)-E (c i)‖≤M*r := by
    apply average_near (hTop i) (hpos i) (hmass i) (hClosed i)
    · exact hEC.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans (hObs i hi))
    · intro x hx
      have hX:x∈S:=hObs i hi ((Metric.closedBall_subset_closedBall (by linarith)) hx)
      have hxr:‖x-c i‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
      exact (hLip hX (hIn i hi)).trans (mul_le_mul_of_nonneg_left hxr hM)
  have hPoint (i:Fin 4) (hi:i=0∨i=2):
      Integrable (fun x:Plane=>ρ i x • P x) volume ∧
      Integrable (fun x:Plane=>ρ i x*‖x-c i‖^2) volume ∧
      ‖(∫x:Plane,ρ i x • P x)-P (c i)‖≤H*variance (ρ i) := by
    have hProps (x:Plane) (hx:‖x-c i‖<2*r):=
      NeutralPairPointField.properties m d x hell
        (by rw [hp]; exact (hGap x (hObs i hi (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.le))).1)
        (by rw [hm]; exact (hGap x (hObs i hi (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.le))).2)
    exact average_centroid_bound hr (hTop i) (hpos i) (hmass i) (hs i)
      (fun x hx=>(hProps x hx).1.of_le (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤⊤)))
      (fun x hx=>(hProps x hx).2.2.2.2.2)
  have hObsEq (i:Fin 4) (hi:i=0∨i=2):
      averagingError ρ i 1-averagingError ρ i 3=
        ((∫x:Plane,ρ i x • P x)-P (c i))+(∫x:Plane,ρ i x • E x) := by
    have hF1:=pairAverage_fubini (h1 i) (hTop i) (h1 1)
    have hF3:=pairAverage_fubini (h1 i) (hTop i) (h1 3)
    have he:(fun x:Plane=>ρ i x • P x+ρ i x • E x)=
        fun x:Plane=>ρ i x • canonicalVelocity (ρ 1) x-ρ i x • canonicalVelocity (ρ 3) x := by
      funext x
      rw [hPdef]
      dsimp only [E]
      simp only [smul_sub]
      module
    have hSum:(∫x:Plane,ρ i x • P x)+(∫x:Plane,ρ i x • E x)=
        pairAverage (ρ i) (ρ 1)-pairAverage (ρ i) (ρ 3) := by
      rw [←integral_add (hPoint i hi).1 (hNear i hi).1,he,
        integral_sub hF1.2.1 hF3.2.1,←hF1.2.2.2.1,←hF3.2.2.2.1]
    dsimp only [averagingError]
    rw [hPdef]
    dsimp only [c] at hSum ⊢
    linear_combination -hSum
  have hEaverage:‖(∫x:Plane,ρ 0 x • E x)-(∫x:Plane,ρ 2 x • E x)‖≤
      M*(‖c 0-c 2‖+2*r) := by
    have he:(∫x:Plane,ρ 0 x • E x)-(∫x:Plane,ρ 2 x • E x)=
        ((∫x:Plane,ρ 0 x • E x)-E (c 0))+(E (c 0)-E (c 2))+
        (E (c 2)-(∫x:Plane,ρ 2 x • E x)) := by module
    rw [he]
    calc
      _≤‖(∫x:Plane,ρ 0 x • E x)-E (c 0)‖+‖E (c 0)-E (c 2)‖+
          ‖E (c 2)-(∫x:Plane,ρ 2 x • E x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _≤M*r+M*‖c 0-c 2‖+M*r := by
        rw [norm_sub_rev (E (c 2))]
        exact add_le_add (add_le_add (hNear 0 (Or.inl rfl)).2 (hLip (hIn 0 (Or.inl rfl)) (hIn 2 (Or.inr rfl))))
          (hNear 2 (Or.inr rfl)).2
      _=_ := by ring
  have hFinal:‖(averagingError ρ 0 1-averagingError ρ 0 3)-
      (averagingError ρ 2 1-averagingError ρ 2 3)‖≤
      H*(variance (ρ 0)+variance (ρ 2))+M*(‖c 0-c 2‖+2*r) := by
    rw [hObsEq 0 (Or.inl rfl),hObsEq 2 (Or.inr rfl),←sub_add_sub_comm]
    apply (norm_add_le _ _).trans
    exact (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hPoint 0 (Or.inl rfl)).2.2 (hPoint 2 (Or.inr rfl)).2.2)) hEaverage).trans_eq (by ring)
  have he:(averagingError ρ 0 1-averagingError ρ 0 3)-
      (averagingError ρ 2 1-averagingError ρ 2 3)=
        averagingError ρ 0 1-averagingError ρ 0 3-averagingError ρ 2 1+averagingError ρ 2 3 := by module
  rw [he] at hFinal
  exact hFinal

end EulerLean.Patch.NeutralCompanionAveragingDifference
