import EulerLean.Patch.PhysicalMovingBallGradientC1
import EulerLean.Patch.CanonicalCentroidC1

/-!
# Actual same-index companion material identity in any fixed pair frame

Source PDF25--26,31--32. The complement of a fixed tag set P remains the
ACTUAL signed canonical patch field. The SAME original canonical total
and tag transports derive each actual centroid's closed AC/interior C1.
Honest closed centered source carriers and a strict receiving/source
margin construct the genuine compact off-pole tubes internally.

Every original signed D2K material row is integrable before the actual
spatial gradient of the finite companion field is differentiated in time.
The resulting full joint C1/material identity holds on the UNION of all
receiving balls for j in P and for EVERY SPACE-frozen direction v. Thus
one may evaluate v at Frozen.physical(P,i), independently of receiver j,
without differentiating that frozen velocity curve. Its companion tags
are not replaced by points and the original total self velocity remains
inside each material row. No time-infinity, endpoint jet, numerical
material bound, current regularity certificate or new PDE is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionMaterialC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def field (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→ℝ→Plane→ℝ)
    (P:Finset (Fin 4)) (t:ℝ) (x:Plane):Plane :=
  ∑ l∈Finset.univ\P,(Γ*ε l) • canonicalVelocity (μ l t) x

def gradient (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→ℝ→Plane→ℝ)
    (P:Finset (Fin 4)) (p:ℝ×Plane):Plane→L[ℝ]Plane :=
  fderiv ℝ (field Γ ε μ P p.1) p.2

def materialRate (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→ℝ→Plane→ℝ)
    (Ω:ℝ→Plane→ℝ) (P:Finset (Fin 4)) (p:ℝ×Plane) (v:Plane):Plane→L[ℝ]Plane :=
  ∑ l∈Finset.univ\P,∫ y:Plane,ExteriorMaterialRate.materialDensity
    (fun z=>(Γ*ε l)*μ l p.1 z) p.2 v (canonicalVelocity (Ω p.1)) y

def domain (T r:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (P:Finset (Fin 4)):Set (ℝ×Plane) :=
  ⋃ j:P,PhysicalMovingBallGradientC1.domain T r (centroid (μ j))

theorem gradient_c1_material {T r s ell:ℝ} (hT:0<T) (hmargin:r+s<ell)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (ε:Fin 4→ℝ) (P:Finset (Fin 4))
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀l,Flow.ExactTransportOn T (μ l) (μ₀ l) X)
    (h1:∀l,MemLp (μ₀ l) 1 volume) (hc:∀l,HasCompactSupport (μ₀ l))
    (hμ:∀l,AEStronglyMeasurable (Function.uncurry (μ l))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centroid (μ l) t) s→μ l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ j) t-centroid (μ l) t‖) :
    IsOpen (domain T r μ P) ∧
      ContDiffOn ℝ 1 (gradient Γ ε μ P) (domain T r μ P) ∧
      ∀p∈domain T r μ P,∀v:Plane,
        (∀l∈Finset.univ\P,Integrable (ExteriorMaterialRate.materialDensity
          (fun z=>(Γ*ε l)*μ l p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (gradient Γ ε μ P) p (1,v)=materialRate Γ ε μ Ω P p v := by
  let J:Finset (Fin 4):=Finset.univ\P
  let U (j:Fin 4):=PhysicalMovingBallGradientC1.domain T r (centroid (μ j))
  have hCent (l:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr l)
    (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l)
  have hb (l:Fin 4):ContinuousOn (centroid (μ l)) (Icc (0:ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using (hCent l).2.1.continuousOn
  have hOpen (j:Fin 4):IsOpen (U j):=by
    have hInv:ContinuousOn (fun p:ℝ×Plane=>p.2-centroid (μ j) p.1)
        (Ioo (0:ℝ) T×ˢuniv):=
      continuousOn_snd.sub ((hCent j).2.2.2.2.continuousOn.comp continuousOn_fst (fun _ hp=>hp.1))
    have hh:=hInv.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
      (Metric.isOpen_ball (x:=(0:Plane)) (ε:=r))
    convert! hh using 1
    ext p
    simp only [U,PhysicalMovingBallGradientC1.domain,mem_ofPred_eq,mem_inter_iff,mem_prod,
      mem_univ,and_true,mem_preimage,Metric.mem_ball,dist_eq_norm,sub_zero]
  have hSingle (j:Fin 4) (hj:j∈P) (l:Fin 4) (hl:l∈J):=
    PhysicalMovingBallGradientC1.gradient_c1_material hT hmargin
      (hCent j).2.1 (hCent j).2.2.2.2 (hb l)
      (fun t ht=>hsep t ht j hj l hl) hflow hΩtr hΩ1 hΩTop (htr l)
      (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l) (fun t ht=>hcarrier t ht l hl)
  let A (p:ℝ×Plane):=∑l∈J,(Γ*ε l) • PhysicalMovingBallGradientC1.gradient (μ l) p
  have hEq (j:Fin 4) (hj:j∈P) (p:ℝ×Plane) (hp:p∈U j):A p=gradient Γ ε μ P p:=by
    have hd (l:Fin 4) (hl:l∈J):HasFDerivAt (canonicalVelocity (μ l p.1))
        (fderiv ℝ (canonicalVelocity (μ l p.1)) p.2) p.2:=by
      have hactive:∀ᵐy∂(volume:Measure Plane),μ l p.1 y≠0→ell-r-s≤‖p.2-y‖:=by
        filter_upwards [hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ l hl] with y hy hn
        have hymem:y∈Metric.closedBall (centroid (μ l) p.1) s:=by
          by_contra hout
          exact hn (hy hout)
        have hxy:=dist_triangle4 (centroid (μ j) p.1) p.2 y (centroid (μ l) p.1)
        have hxr:=Metric.mem_ball.mp hp.2
        have hys:=Metric.mem_closedBall.mp hymem
        have hdist:=hsep p.1 ⟨hp.1.1.le,hp.1.2.le⟩ j hj l hl
        rw [dist_comm (centroid (μ j) p.1) p.2] at hxy
        simp only [dist_eq_norm] at hxy hxr hys
        linarith only [hxy,hxr,hys,hdist]
      have hCur:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr l)
        (h1 l) p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hCur)
        aemeasurable_id (by linarith only [hmargin]:0<ell-r-s) hactive).2.2.differentiableAt.hasFDerivAt
    have he:field Γ ε μ P p.1=∑l∈J,(Γ*ε l) • canonicalVelocity (μ l p.1):=by
      funext x
      simp only [field,J,Finset.sum_apply,Pi.smul_apply]
    have hD:=HasFDerivAt.sum (fun l hl=>(hd l hl).const_smul (Γ*ε l))
    simpa only [A,gradient,PhysicalMovingBallGradientC1.gradient,he] using hD.fderiv.symm
  have hC1 (j:Fin 4) (hj:j∈P):ContDiffOn ℝ 1 (gradient Γ ε μ P) (U j):=
    (ContDiffOn.sum (fun l hl=>(hSingle j hj l hl).2.1.const_smul (Γ*ε l))).congr
      (fun p hp=>(hEq j hj p hp).symm)
  refine ⟨isOpen_iUnion (fun j:P=>hOpen j),
    ContDiffOn.iUnion_of_isOpen (fun j:P=>hC1 j j.property) (fun j:P=>hOpen j),?_⟩
  intro p hp v
  obtain ⟨j,hp⟩:=mem_iUnion.mp hp
  have hRows (l:Fin 4) (hl:l∈J):Integrable (ExteriorMaterialRate.materialDensity
      (fun z=>(Γ*ε l)*μ l p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume:=by
    have hi:=((hSingle j j.property l hl).2.2 p hp v).1
    have he:ExteriorMaterialRate.materialDensity (fun z=>(Γ*ε l)*μ l p.1 z)
        p.2 v (canonicalVelocity (Ω p.1))=fun y=>(Γ*ε l) •
          ExteriorMaterialRate.materialDensity (μ l p.1) p.2 v (canonicalVelocity (Ω p.1)) y:=by
      funext y
      simp only [ExteriorMaterialRate.materialDensity,mul_smul]
    rw [he]
    convert! hi.smul (Γ*ε l) using 1
  have hD:=HasFDerivAt.fun_sum (fun l hl=>(((hSingle j j.property l hl).2.1.contDiffAt
    ((hOpen j).mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (Γ*ε l))
  have hDA:HasFDerivAt A (∑l∈J,(Γ*ε l) •
      fderiv ℝ (PhysicalMovingBallGradientC1.gradient (μ l)) p) p:=hD
  have hDF:=hDA.congr_of_eventuallyEq (by
    filter_upwards [(hOpen j).mem_nhds hp] with z hz
    exact (hEq j j.property z hz).symm)
  refine ⟨hRows,?_⟩
  rw [hDF.fderiv]
  simp only [sum_apply,smul_apply,materialRate,J]
  apply Finset.sum_congr rfl
  intro l hl
  rw [((hSingle j j.property l hl).2.2 p hp v).2]
  simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]

end EulerLean.Patch.CanonicalPairCompanionMaterialC1
