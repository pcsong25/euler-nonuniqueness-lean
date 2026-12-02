import EulerLean.Patch.SourceNeutralCompanionSharp
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual cross-center and averaged companion differences on a true convex tube. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceSharpCompanionCrossCenter
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open scoped ENNReal Topology

private theorem near_midpoint {d:ℝ} (a b:Plane) (hab:‖a-b‖≤2*d):
    ‖a-(a+b)/2‖≤d ∧ ‖b-(a+b)/2‖≤d:=by
  have ha:a-(a+b)/2=(a-b)/2:=by ring
  have hb:b-(a+b)/2= -(a-b)/2:=by ring
  rw [ha,hb,norm_div,norm_div,norm_neg,Complex.norm_two]
  constructor <;> linarith only [hab]

private theorem average_near {ρ:Plane→ℝ} {F:Plane→Plane} {b:Plane} {M:ℝ}
    (h1:Integrable ρ volume) (hp:∀ᵐx∂(volume:Measure Plane),0≤ρ x) (hm:(∫x,ρ x)=1)
    (hF:Integrable (fun x=>ρ x • F x) volume)
    (hB:∀ᵐx∂(volume:Measure Plane),ρ x≠0→‖F x-F b‖≤M):
    ‖(∫x,ρ x • F x)-F b‖≤M:=by
  have he:(∫x,ρ x • (F x-F b))=(∫x,ρ x • F x)-F b:=by
    simp_rw [smul_sub]
    rw [integral_sub hF (h1.smul_const (F b)),integral_smul_const,hm,one_smul]
  rw [←he]
  calc
    _≤∫x,ρ x*M:=by
      apply norm_integral_le_of_norm_le (h1.mul_const M)
      filter_upwards [hp,hB] with x hx hb
      by_cases hz:ρ x=0
      · simp [hz]
      · rw [norm_smul,Real.norm_of_nonneg hx]
        exact mul_le_mul_of_nonneg_left (hb hz) hx
    _=M:=by rw [integral_mul_const,hm,one_mul]

/-- True probability averages in one convex region, with simultaneous
physical support localization. The derivative bound is on the actual field. -/
theorem average_difference (ν:Fin 2→Plane→ℝ) (F:Plane→Plane) {r A:ℝ}
    (hA:0≤A) (h1:∀i,Integrable (ν i) volume) (hTop:∀i,MemLp (ν i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤ν i x) (hmass:∀i,(∫x,ν i x)=1)
    (hcar:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (ν i)) r→ν i x=0)
    (hC:∀i,ContinuousOn F (Metric.closedBall (center (ν i)) r))
    {S:Set Plane} (hS:Convex ℝ S) (hc:∀i,center (ν i)∈S)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),ν i x≠0→x∈S)
    (hD:∀x∈S,DifferentiableAt ℝ F x) (hBound:∀x∈S,‖fderiv ℝ F x‖≤A):
    (∀i,Integrable (fun x=>ν i x • F x) volume) ∧
    ‖(∫x,ν 0 x • F x)-(∫x,ν 1 x • F x)‖≤A*(‖center (ν 0)-center (ν 1)‖+2*r):=by
  have hLip {x y:Plane} (hx:x∈S) (hy:y∈S):‖F x-F y‖≤A*‖x-y‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hD hBound hy hx
  have hI (i:Fin 2):=CenteredDensityEstimate.integrable_weighted (hTop i) (hcar i) (hC i)
  have hE (i:Fin 2):‖(∫x,ν i x • F x)-F (center (ν i))‖≤A*r:=by
    apply average_near (h1 i) (hpos i) (hmass i) (hI i)
    filter_upwards [hcar i,hs i] with x hx hsx hn
    have hin:x∈Metric.closedBall (center (ν i)) r:=by_contra fun hout=>hn (hx hout)
    have hh:‖x-center (ν i)‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    exact (hLip (hsx hn) (hc i)).trans (mul_le_mul_of_nonneg_left hh hA)
  refine ⟨hI,?_⟩
  have he:(∫x,ν 0 x • F x)-(∫x,ν 1 x • F x)=
    ((∫x,ν 0 x • F x)-F (center (ν 0)))+(F (center (ν 0))-F (center (ν 1)))+
      (F (center (ν 1))-(∫x,ν 1 x • F x)):=by module
  rw [he]
  have hn:‖F (center (ν 1))-(∫x,ν 1 x • F x)‖≤A*r:=by rw [norm_sub_rev];exact hE 1
  exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hE 0) (hLip (hc 0) (hc 1))) hn)).trans_eq (by ring)

/-- The average difference is integrated from true spatial Lipschitz bounds,
including BOTH source and observer probability patches. -/
theorem on_probabilities {Γ d ell:ℝ} (hΓ:0≤Γ) (hd:0<d) (hfar:4*d≤ell)
    (ν μ:Fin 2→Plane→ℝ)
    (hν1:∀i,Integrable (ν i) volume) (hνTop:∀i,MemLp (ν i) ⊤ volume)
    (hνpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤ν i x) (hνmass:∀i,(∫x,ν i x)=1)
    (hμ1:∀i,Integrable (μ i) volume) (hμpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i x)
    (hμmass:∀i,(∫x,μ i x)=1)
    (hνcar:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (ν i)) (d/4)→ν i x=0)
    (hμcar:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ i)) (d/4)→μ i x=0)
    (hνlen:‖center (ν 0)-center (ν 1)‖≤2*d) (hμlen:‖center (μ 0)-center (μ 1)‖≤2*d)
    (hsep:ell≤‖(center (ν 0)+center (ν 1))/2-(center (μ 0)+center (μ 1))/2‖):
    let F:=SourceNeutralCompanionSharp.field Γ μ
    ‖F (center (ν 0))-F (center (ν 1))‖≤(320*Γ*d/ell^3)*‖center (ν 0)-center (ν 1)‖ ∧
    ‖F (center (ν 0))-F (center (ν 1))‖/‖center (ν 0)-center (ν 1)‖≤320*Γ*d/ell^3 ∧
    (∀i,Integrable (fun x=>ν i x • F x) volume) ∧
    ‖(∫x,ν 0 x • F x)-(∫x,ν 1 x • F x)‖≤800*Γ*d^2/ell^3:=by
  let F:=SourceNeutralCompanionSharp.field Γ μ
  let b:=fun i=>center (ν i)
  let m:Plane:=(b 0+b 1)/2
  let A:ℝ:=320*Γ*d/ell^3
  have hell:0<ell:=by linarith only [hd,hfar]
  have hA:0≤A:=by dsimp only [A];positivity
  have hc:∀i:Fin 2,‖b i-m‖≤d:=by
    intro i
    fin_cases i
    · exact (near_midpoint _ _ hνlen).1
    · exact (near_midpoint _ _ hνlen).2
  have hObs (i:Fin 2):Metric.closedBall (b i) (d/4)⊆Metric.closedBall m (5*d/4):=by
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm] at hx ⊢
    linarith only [hx,hc i,norm_sub_le_norm_sub_add_norm_sub x (b i) m]
  have hB (i:Fin 2):b i∈Metric.closedBall m (5*d/4):=
    hObs i (Metric.mem_closedBall_self (by positivity))
  have hPoint (x:Plane) (hx:x∈Metric.closedBall m (5*d/4)):=
    SourceNeutralCompanionSharp.pair_neighborhood hΓ hd hfar μ hμ1 hμpos hμmass hμcar hμlen m x hsep hx
  have hLip {x y:Plane} (hx:x∈Metric.closedBall m (5*d/4)) (hy:y∈Metric.closedBall m (5*d/4)):
      ‖F x-F y‖≤A*‖x-y‖:=
    (convex_closedBall m (5*d/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hPoint z hz).1.differentiableAt) (fun z hz=>(hPoint z hz).2.2.2.1) hy hx
  have hCross:=hLip (hB 0) (hB 1)
  have hC (i:Fin 2):ContinuousOn F (Metric.closedBall (b i) (d/4)):=fun x hx=>
    (hPoint x (hObs i hx)).1.continuousAt.continuousWithinAt
  have hI (i:Fin 2):Integrable (fun x=>ν i x • F x) volume:=
    CenteredDensityEstimate.integrable_weighted (hνTop i) (hνcar i) (hC i)
  have hAvg (i:Fin 2):‖(∫x,ν i x • F x)-F (b i)‖≤A*(d/4):=by
    apply average_near (hν1 i) (hνpos i) (hνmass i) (hI i)
    filter_upwards [hνcar i] with x hx hn
    have hin:x∈Metric.closedBall (b i) (d/4):=by_contra fun hout=>hn (hx hout)
    have hh:‖x-b i‖≤d/4:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    exact (hLip (hObs i hin) (hB i)).trans (mul_le_mul_of_nonneg_left hh hA)
  refine ⟨hCross,?_,hI,?_⟩
  · change ‖F (b 0)-F (b 1)‖/‖b 0-b 1‖≤A
    by_cases hz:b 0=b 1
    · simp only [hz,sub_self,norm_zero,div_zero]
      exact hA
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mpr hCross
  · have he:(∫x,ν 0 x • F x)-(∫x,ν 1 x • F x)=
        ((∫x,ν 0 x • F x)-F (b 0))+(F (b 0)-F (b 1))+(F (b 1)-(∫x,ν 1 x • F x)):=by module
    rw [he]
    have hn:‖F (b 1)-(∫x,ν 1 x • F x)‖≤A*(d/4):=by rw [norm_sub_rev];exact hAvg 1
    have hh:=((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (hAvg 0) hCross) hn)
    have hl:=mul_le_mul_of_nonneg_left hνlen hA
    exact hh.trans ((by linarith only [hl]:A*(d/4)+A*‖b 0-b 1‖+A*(d/4)≤A*(5*d/2)).trans_eq (by dsimp only [A];ring))

end EulerLean.Patch.SourceSharpCompanionCrossCenter
