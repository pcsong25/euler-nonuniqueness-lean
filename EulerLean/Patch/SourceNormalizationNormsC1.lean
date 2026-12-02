import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Patch.SourceExteriorNormIdentification
import EulerLean.Euler.RestrictedSpatialLpScaling
import Mathlib.Algebra.Order.Ring.Finset

/-!
# Actual normalized literal source norms

Source PDF pp.23--24: the unshifted map is t=tin+tau*s, x=d*y,
tau=d^2/Gamma. Physical receivers have radius d*r and normalized
receivers radius r. The ORIGINAL spatial/material jets first scale by
tau, tau*d, tau^2, with epsilon versus Gamma*epsilon point directions.
Actual continuity on physical CLOSED receivers establishes genuine
restricted MemLp infinity and finite raw norms. The restricted planar
Lebesgue dilation then gives raw identities BEFORE any toReal formula.
The material frozen index and receiving-ball index are independent.

No desired norm, incoming L-infinity certificate, endpoint material jet,
time infinity, density/flow normalization, rotation budget or history
construction is assumed or claimed. Spatial data suffice for A/H;
B uses actual physical gradient C1 on an OPEN neighborhood of the queried
physical receivers, which may lie only at INTERIOR physical times.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizationNormsC1
open Set Filter MeasureTheory MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal NNReal Topology
variable {ι : Type*} [Fintype ι]

private theorem receivers_memLp {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (b : ι → Plane) {F : Plane → E}
    (hF : ∀ i, ContinuousOn F (Metric.closedBall (b i) r)) :
    MemLp F ⊤ ((volume : Measure Plane).restrict (⋃ i,Metric.ball (b i) r)) := by
  have hC := ContinuousOn.iUnion_of_isOpen
    (fun i => (hF i).mono Metric.ball_subset_closedBall) (fun _ => Metric.isOpen_ball)
  refine ⟨hC.aestronglyMeasurable (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet,?_⟩
  rw [CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq hr hF]
  exact ENNReal.coe_lt_top

/-- Raw spatial identities, genuine membership/finiteness, THEN literal real A/H. -/
theorem spatial_norms {d Γ τ r : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (hr : 0 < r) (tin s : ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    {U : Set Plane} (hU : IsOpen U)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (V (time tin τ s)) U)
    (hTube : ∀ i x, x ∈ Metric.closedBall (b i (time tin τ s)) (d*r) → x ∈ U) :
    let t := time tin τ s
    let bn := centers tin τ d b
    let Vn := velocity tin τ d V
    let Np := SourceExteriorNormIdentification.neighborhood (d*r) b t
    let Nn := SourceExteriorNormIdentification.neighborhood r bn s
    let Ap := eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤ ((volume : Measure Plane).restrict Np)
    let Hp := eLpNorm (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤ ((volume : Measure Plane).restrict Np)
    let An := eLpNorm (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) ⊤ ((volume : Measure Plane).restrict Nn)
    let Hn := eLpNorm (fun y => spatialHessian (Function.uncurry Vn) (s,y)) ⊤ ((volume : Measure Plane).restrict Nn)
    Ap < ⊤ ∧ Hp < ⊤ ∧ An < ⊤ ∧ Hn < ⊤ ∧
      An=ENNReal.ofReal τ*Ap ∧ Hn=ENNReal.ofReal (τ*d)*Hp ∧
      MemLp (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤ ((volume : Measure Plane).restrict Np) ∧
      MemLp (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤ ((volume : Measure Plane).restrict Np) ∧
      MemLp (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) ⊤ ((volume : Measure Plane).restrict Nn) ∧
      MemLp (fun y => spatialHessian (Function.uncurry Vn) (s,y)) ⊤ ((volume : Measure Plane).restrict Nn) ∧
      SourceExteriorNormIdentification.spatialNorm r bn Vn s=
        τ*SourceExteriorNormIdentification.spatialNorm (d*r) b V t ∧
      SourceExteriorNormIdentification.hessianNorm r bn Vn s=
        (τ*d)*SourceExteriorNormIdentification.hessianNorm (d*r) b V t := by
  have hτp : 0 < τ := by rw [hτ]; exact div_pos (sq_pos_of_pos hd) hΓ
  have hτd : 0 < τ*d := mul_pos hτp hd
  have hDG := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hV
  have hDH := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hDG.2
  have hP := receivers_memLp (mul_pos hd hr) (fun i => b i (time tin τ s))
    (fun i => hDG.2.continuousOn.mono (hTube i))
  have hQ := receivers_memLp (mul_pos hd hr) (fun i => b i (time tin τ s))
    (fun i => hDH.2.continuousOn.mono (hTube i))
  have hGeom := Euler.RestrictedSpatialLpScaling.preimage_iUnion_balls hd
    (fun i => b i (time tin τ s)) r
  have hA := Euler.RestrictedSpatialLpScaling.memLp_and_real_top_scaled hd τ
    (⋃ i,Metric.ball (b i (time tin τ s)) (d*r)) hP
  have hH := Euler.RestrictedSpatialLpScaling.memLp_and_real_top_scaled hd (τ*d)
    (⋃ i,Metric.ball (b i (time tin τ s)) (d*r)) hQ
  rw [hGeom] at hA hH
  have heA : (fun y => spatialJacobian (Function.uncurry (velocity tin τ d V)) (s,y))=
      (fun y => τ • spatialJacobian (Function.uncurry V) (time tin τ s,d • y)) := by
    funext y
    exact spatialJacobian_velocity hd tin τ V (s,y)
  have heH : (fun y => spatialHessian (Function.uncurry (velocity tin τ d V)) (s,y))=
      (fun y => (τ*d) • spatialHessian (Function.uncurry V) (time tin τ s,d • y)) := by
    funext y
    exact spatialHessian_velocity hd tin τ V (s,y)
  have hRawA := Euler.RestrictedSpatialLpScaling.eLpNorm_top_iUnion_balls_scaled hd τ
    (fun i => b i (time tin τ s)) r (fun x => spatialJacobian (Function.uncurry V) (time tin τ s,x))
  have hRawH := Euler.RestrictedSpatialLpScaling.eLpNorm_top_iUnion_balls_scaled hd (τ*d)
    (fun i => b i (time tin τ s)) r (fun x => spatialHessian (Function.uncurry V) (time tin τ s,x))
  rw [abs_of_pos hτp] at hRawA
  rw [abs_of_pos hτd] at hRawH
  dsimp only
  simp only [SourceExteriorNormIdentification.neighborhood,centers,heA,heH]
  refine ⟨hP.2,hQ.2,hA.1.2,hH.1.2,hRawA,hRawH,hP,hQ,hA.1,hH.1,?_,?_⟩
  · change (eLpNorm (fun y => spatialJacobian (Function.uncurry (velocity tin τ d V)) (s,y)) ⊤
        ((volume : Measure Plane).restrict (⋃ i,Metric.ball (d⁻¹ • b i (time tin τ s)) r))).toReal=
      τ*(eLpNorm (fun x => spatialJacobian (Function.uncurry V) (time tin τ s,x)) ⊤
        ((volume : Measure Plane).restrict (⋃ i,Metric.ball (b i (time tin τ s)) (d*r)))).toReal
    rw [heA,hRawA,ENNReal.toReal_mul,ENNReal.toReal_ofReal hτp.le]
  · change (eLpNorm (fun y => spatialHessian (Function.uncurry (velocity tin τ d V)) (s,y)) ⊤
        ((volume : Measure Plane).restrict (⋃ i,Metric.ball (d⁻¹ • b i (time tin τ s)) r))).toReal=
      (τ*d)*(eLpNorm (fun x => spatialHessian (Function.uncurry V) (time tin τ s,x)) ⊤
        ((volume : Measure Plane).restrict (⋃ i,Metric.ball (b i (time tin τ s)) (d*r)))).toReal
    rw [heH,hRawH,ENNReal.toReal_mul,ENNReal.toReal_ofReal hτd.le]

variable [DecidableEq ι]

/-- FULL frozen-i/receiver-j material norm scaling where actual physical gradient C1 holds. -/
theorem material_norm {d Γ τ r : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (hr : 0 < r) (tin s : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j (time tin τ s)) (d*r) → (time tin τ s,x) ∈ S) :
    let t := time tin τ s
    let bn := centers tin τ d b
    let Vn := velocity tin τ d V
    let Np := SourceExteriorNormIdentification.neighborhood (d*r) b t
    let Nn := SourceExteriorNormIdentification.neighborhood r bn s
    let Fp := fun i x => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V t i) (t,x)
    let Fn := fun i y => materialJacobian (Function.uncurry Vn)
      (PrescribedExteriorTransport.sourcePointVelocity ε bn Vn s i) (s,y)
    let Bp := Finset.univ.sup (fun i => eLpNorm (Fp i) ⊤ ((volume : Measure Plane).restrict Np))
    let Bn := Finset.univ.sup (fun i => eLpNorm (Fn i) ⊤ ((volume : Measure Plane).restrict Nn))
    Bp < ⊤ ∧ Bn < ⊤ ∧ Bn=ENNReal.ofReal (τ^2)*Bp ∧
      (∀ i, MemLp (Fp i) ⊤ ((volume : Measure Plane).restrict Np)) ∧
      (∀ i, MemLp (Fn i) ⊤ ((volume : Measure Plane).restrict Nn)) ∧
      SourceExteriorNormIdentification.materialNorm r ε bn Vn s=
        τ^2*SourceExteriorNormIdentification.materialNorm (d*r) (fun j => Γ*ε j) b V t := by
  let t := time tin τ s
  let Np := SourceExteriorNormIdentification.neighborhood (d*r) b t
  let Nn := SourceExteriorNormIdentification.neighborhood r (centers tin τ d b) s
  let Fp := fun i x => materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V t i) (t,x)
  let Fn := fun i y => materialJacobian (Function.uncurry (velocity tin τ d V))
    (PrescribedExteriorTransport.sourcePointVelocity ε (centers tin τ d b) (velocity tin τ d V) s i) (s,y)
  have hD := hG.continuousOn_fderiv_of_isOpen hS le_rfl
  have hFields (i j : ι) : ContinuousOn (Fp i) (Metric.closedBall (b j t) (d*r)) :=
    (hD.comp (continuousOn_const.prodMk continuousOn_id) (hTube j)).clm_apply continuousOn_const
  have hP (i : ι) : MemLp (Fp i) ⊤ ((volume : Measure Plane).restrict Np) :=
    receivers_memLp (mul_pos hd hr) (fun j => b j t) (hFields i)
  have hGeom : (fun y : Plane => d • y) ⁻¹' Np=Nn := by
    simpa only [Np,Nn,SourceExteriorNormIdentification.neighborhood,centers] using
      Euler.RestrictedSpatialLpScaling.preimage_iUnion_balls hd (fun j => b j t) r
  have hInside (y : Plane) (hy : y ∈ Nn) : (t,d • y) ∈ S := by
    have hdy : d • y ∈ Np := by rw [← hGeom] at hy; exact hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hdy
    exact hTube j _ (Metric.ball_subset_closedBall hj)
  have hEq (i : ι) : Fn i =ᵐ[(volume : Measure Plane).restrict Nn] (fun y => τ^2 • Fp i (d • y)) := by
    filter_upwards [ae_restrict_mem (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet] with y hy
    exact materialJacobian_source_of_contDiffOn hd hΓ hτ tin ε b V (s,y) i hS hG (hInside y hy)
  have hN (i : ι) : MemLp (Fn i) ⊤ ((volume : Measure Plane).restrict Nn) := by
    have hh := Euler.RestrictedSpatialLpScaling.memLp_and_real_top_scaled hd (τ^2) Np (hP i)
    rw [hGeom] at hh
    exact MemLp.ae_eq (hEq i).symm hh.1
  have hRaw (i : ι) : eLpNorm (Fn i) ⊤ ((volume : Measure Plane).restrict Nn)=
      ENNReal.ofReal (τ^2)*eLpNorm (Fp i) ⊤ ((volume : Measure Plane).restrict Np) := by
    rw [eLpNorm_congr_ae (hEq i)]
    have hh := Euler.RestrictedSpatialLpScaling.eLpNorm_top_scaled hd (τ^2) Np (Fp i)
    rw [hGeom,abs_of_nonneg (sq_nonneg τ)] at hh
    exact hh
  have hMax : (Finset.univ.sup fun i => eLpNorm (Fn i) ⊤ ((volume : Measure Plane).restrict Nn))=
      ENNReal.ofReal (τ^2)*(Finset.univ.sup fun i => eLpNorm (Fp i) ⊤ ((volume : Measure Plane).restrict Np)) := by
    simp_rw [hRaw]
    exact (Finset.mul_sup₀ _ _ _).symm
  have hPfinite : (Finset.univ.sup fun i => eLpNorm (Fp i) ⊤ ((volume : Measure Plane).restrict Np)) < ⊤ := by
    rw [show (Finset.univ.sup fun i => eLpNorm (Fp i) ⊤ ((volume : Measure Plane).restrict Np))=
      ((Finset.univ.sup fun ij : ι × ι => CompactBallEssentialNorm.closedBallNorm
        (b ij.2 t) (d*r) (Fp ij.1) : ℝ≥0) : ℝ≥0∞) from
          CompactBallEssentialNorm.max_eLpNorm_top_iUnion_balls_eq (mul_pos hd hr) hFields]
    exact ENNReal.coe_lt_top
  dsimp only
  refine ⟨hPfinite,?_,hMax,hP,hN,?_⟩
  · rw [hMax]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPfinite
  · change (Finset.univ.sup fun i => eLpNorm (Fn i) ⊤ ((volume : Measure Plane).restrict Nn)).toReal=_
    rw [hMax,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg τ)]
    rfl

end EulerLean.Patch.SourceNormalizationNormsC1
