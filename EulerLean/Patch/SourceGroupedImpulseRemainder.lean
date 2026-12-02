import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.ClusterEnergy
import EulerLean.Vortex.GeneralPairs

/-!
# Actual neutral-pair remainder for the generated signed impulse

Source PDF43--44, the grouped remainder preceding (5.5). The ambient
C2 field and actual Hessian cap hold on ONE honest convex region S.
The genuine derivative of the affine-subtracted remainder Q satisfies
norm(DQ(z)) <= H*norm(z-b). Both endpoints of each pair and the entire
pair segment lie in S. A PRIMARY segment mean-value estimate gives
norm(Q(p)-Q(q)) <= H*norm(p-q)*(norm((p+q)/2-b)+norm(p-q)).
No clearance of an unproved Taylor segment is inserted.

For four actual unit-probability densities, the original common AE
carrier first gives genuine first integrability and centroid membership.
The existing actual Taylor-average theorem gives the component error
H*Var_i at each actual centroid. Signed first/velocity row integrability
precedes finite integral expansion. The literal signs (+,+,-,-) group
as the actual pairs (0,2) and (1,3), retaining the product of pair length
and midpoint displacement, plus ALL FOUR actual variances.

The linear term is DV(b) applied to the ACTUAL generated raw impulse
integral. Neutrality cancels only the constant mass term; the impulse is
not assumed zero. Gamma is arbitrary real. No unsigned whole-cluster
center-square estimate, desired impulse law, temporal pair geometry,
growth bound, phase, new frame or PDE certificate is an input or output.
This static source-local estimate does not assert the full (5.5).
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceGroupedImpulseRemainder
open Set Filter MeasureTheory CorrectedEnergyStatic Vortex ConfigurationField
open scoped ENNReal

/-- Actual ambient derivatives on the whole convex region control the
remainder difference while preserving the neutral-pair product. -/
theorem pair_remainder_bound {V : Plane → Plane} {S : Set Plane} {H : ℝ}
    (hS : Convex ℝ S) (hV : ∀ z ∈ S, ContDiffAt ℝ 2 V z)
    (hH : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ H)
    {b p q : Plane} (hb : b ∈ S) (hp : p ∈ S) (hq : q ∈ S) :
    ‖(V p-V b-fderiv ℝ V b (p-b))-(V q-V b-fderiv ℝ V b (q-b))‖ ≤
      H*‖p-q‖*(‖(p+q)/2-b‖+‖p-q‖) := by
  have hH0 : 0≤H := (norm_nonneg (fderiv ℝ (fderiv ℝ V) b)).trans (hH b hb)
  have hD (z : Plane) (hz : z∈S) :
      ‖fderiv ℝ V z-fderiv ℝ V b‖≤H*‖z-b‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hV w hw).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
      hH hb hz
  let Q : Plane→Plane := fun z=>V z-V b-fderiv ℝ V b (z-b)
  have hQ (z : Plane) (hz : z∈S) :
      HasFDerivAt Q (fderiv ℝ V z-fderiv ℝ V b) z := by
    have hv := ((hV z hz).differentiableAt (by norm_num)).hasFDerivAt
    convert! (hv.sub_const (V b)).sub ((fderiv ℝ V b).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const b)) using 1
  let D := ‖(p+q)/2-b‖+‖p-q‖
  have hHalf : ‖(p-q)/2‖≤‖p-q‖ := by
    rw [norm_div,show ‖(2:Plane)‖=(2:ℝ) by norm_num]
    exact div_le_self (norm_nonneg _) (by norm_num)
  have hpB : p∈Metric.closedBall b D := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      ‖p-b‖=‖((p+q)/2-b)+(p-q)/2‖:=by congr 1;ring
      _≤‖(p+q)/2-b‖+‖(p-q)/2‖:=norm_add_le _ _
      _≤D:=add_le_add le_rfl hHalf
  have hqB : q∈Metric.closedBall b D := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      ‖q-b‖=‖((p+q)/2-b)-(p-q)/2‖:=by congr 1;ring
      _≤‖(p+q)/2-b‖+‖(p-q)/2‖:=norm_sub_le _ _
      _≤D:=add_le_add le_rfl hHalf
  have hseg := hS.segment_subset hq hp
  have hball := (convex_closedBall b D).segment_subset hqB hpB
  have hm := (convex_segment q p).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hQ z (hseg hz)).differentiableAt)
    (fun z hz => by
      rw [(hQ z (hseg hz)).fderiv]
      exact (hD z (hseg hz)).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hball hz) hH0))
    (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  simpa only [Q,D,mul_right_comm H] using hm

private theorem pair_affine_identity (L : Plane→L[ℝ]Plane)
    (J K vp vq vb p q b : Plane) :
    J-K-L (p-q)=(J-vp)-(K-vq)+((vp-vb-L (p-b))-(vq-vb-L (q-b))) := by
  simp only [map_sub]
  abel

private theorem signed_pair_identity (J : Fin 4→Plane) (Γ : ℝ) :
    (∑i:Fin 4,(Γ*strength i) • J i)=Γ • ((J 0-J 2)+(J 1-J 3)) := by
  simp only [Fin.sum_univ_four,show strength (0:Fin 4)=(1:ℝ) from rfl,
    show strength (1:Fin 4)=(1:ℝ) from rfl,show strength (2:Fin 4)=(-1:ℝ) from rfl,
    show strength (3:Fin 4)=(-1:ℝ) from rfl,mul_one,mul_neg_one,neg_smul,smul_sub,smul_add]
  abel

/-- Actual weighted rows and generated signed impulse precede the grouped
four-tag remainder; all original variances and both actual pairs remain. -/
theorem four_tag {μ : Fin 4→Plane→ℝ} {V : Plane→Plane} {S : Set Plane} {H : ℝ}
    (hS : Convex ℝ S) (hV : ∀z∈S,ContDiffAt ℝ 2 V z)
    (hH : ∀z∈S,‖fderiv ℝ (fderiv ℝ V) z‖≤H)
    (hTop : ∀i,MemLp (μ i) ⊤ volume)
    (hpos : ∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i x)
    (hmass : ∀i,(∫x:Plane,μ i x)=1) {d : Plane} {R : ℝ} (hR : 0≤R)
    (hs : ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall d R→μ i x=0)
    (hsub : Metric.closedBall d R⊆S) {b : Plane} (hb : b∈S) (Γ : ℝ) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let y:=fun i=>center (μ i)
    let I:=∫x:Plane,ω x • x
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun x:Plane=>μ i x • V x) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-y i‖^2) volume) ∧
    Integrable (fun x:Plane=>ω x • x) volume ∧
    Integrable (fun x:Plane=>ω x • V x) volume ∧
    (∫x:Plane,ω x)=0 ∧ I=∑i:Fin 4,w i • y i ∧
    ‖(∫x:Plane,ω x • V x)-fderiv ℝ V b I‖≤H*|Γ| *
      (‖GeneralPairs.d₁ y‖*(‖GeneralPairs.m₁ y-b‖+‖GeneralPairs.d₁ y‖)+
        ‖GeneralPairs.d₂ y‖*(‖GeneralPairs.m₂ y-b‖+‖GeneralPairs.d₂ y‖)+
        ∑i:Fin 4,variance (μ i)) := by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  let y:=fun i=>center (μ i)
  let J:=fun i=>∫x:Plane,μ i x • V x
  let Q:=fun z=>V z-V b-fderiv ℝ V b (z-b)
  have hμ (i:Fin 4):Integrable (μ i) volume:=
    (PairVariance.integrable_centered_moments (hTop i) (hs i) b).1
  have hCenter (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume ∧ y i∈S:=by
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr (hμ i)) (hTop i) (hpos i) (hmass i) hR (hs i)
    exact ⟨hh.1,hsub hh.2.2⟩
  have hAvg (i:Fin 4):=NeutralClusterVelocityTaylor.average_remainder_bound
    hS hV hH (hTop i) (hpos i) (hmass i) (hs i) hsub (hCenter i).2
  have hErr (i:Fin 4):‖J i-V (y i)‖≤H*variance (μ i):=by
    simpa only [y,sub_self,map_zero,sub_zero,norm_zero,zero_pow (by decide : 2≠0),add_zero]
      using (hAvg i).2.2.2.2
  have hPair (i j:Fin 4):‖J i-J j-fderiv ℝ V b (y i-y j)‖≤
      H*(variance (μ i)+variance (μ j)+
        ‖y i-y j‖*(‖(y i+y j)/2-b‖+‖y i-y j‖)):=by
    rw [pair_affine_identity (fderiv ℝ V b) (J i) (J j) (V (y i)) (V (y j)) (V b) (y i) (y j) b]
    calc
      _≤‖(J i-V (y i))-(J j-V (y j))‖+‖Q (y i)-Q (y j)‖:=norm_add_le _ _
      _≤(‖J i-V (y i)‖+‖J j-V (y j)‖)+‖Q (y i)-Q (y j)‖:=
        add_le_add (norm_sub_le _ _) le_rfl
      _≤(H*variance (μ i)+H*variance (μ j))+
          H*‖y i-y j‖*(‖(y i+y j)/2-b‖+‖y i-y j‖):=
        add_le_add (add_le_add (hErr i) (hErr j))
          (pair_remainder_bound hS hV hH hb (hCenter i).2 (hCenter j).2)
      _=_:=by ring
  have hRows (F:Plane→Plane) (hF:∀i,Integrable (fun x:Plane=>μ i x • F x) volume):
      Integrable (fun x:Plane=>ω x • F x) volume ∧
        (∫x:Plane,ω x • F x)=∑i:Fin 4,w i • (∫x:Plane,μ i x • F x):=by
    have hRow (i:Fin 4):Integrable (fun x:Plane=>w i • (μ i x • F x)) volume:=(hF i).smul (w i)
    have hp (x:Plane):ω x • F x=∑i:Fin 4,w i • (μ i x • F x):=by
      simp only [ω,ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
    refine ⟨(integrable_finsetSum Finset.univ (fun i _=>hRow i)).congr
      (Eventually.of_forall fun x=>(hp x).symm),?_⟩
    simp_rw [hp]
    rw [integral_finsetSum Finset.univ (fun i _=>hRow i)]
    simp only [integral_smul]
  have hFirst:=hRows (fun x=>x) (fun i=>(hCenter i).1)
  have hVelocity:=hRows V (fun i=>(hAvg i).1)
  have hNeutral:(∫x:Plane,ω x)=0:=by
    apply ClusterEnergy.neutral_of_unit_masses w μ
      (fun i=>memLp_one_iff_integrable.mpr (hμ i)) hmass
    simp [w,strength,Fin.sum_univ_four]
  refine ⟨fun i=>⟨(hCenter i).1,(hAvg i).1,(hAvg i).2.1⟩,
    hFirst.1,hVelocity.1,hNeutral,hFirst.2,?_⟩
  have hEq:(∫x:Plane,ω x • V x)-fderiv ℝ V b (∫x:Plane,ω x • x)=
      Γ • ((J 0-J 2-fderiv ℝ V b (y 0-y 2))+
        (J 1-J 3-fderiv ℝ V b (y 1-y 3))):=by
    rw [hVelocity.2,hFirst.2,signed_pair_identity,signed_pair_identity,map_smul,←smul_sub,
      map_add,map_sub,map_sub,←sub_add_sub_comm]
    simp only [J,y,CorrectedEnergyStatic.center,map_sub]
  rw [hEq,norm_smul,Real.norm_eq_abs]
  calc
    _≤|Γ| *(‖J 0-J 2-fderiv ℝ V b (y 0-y 2)‖+
        ‖J 1-J 3-fderiv ℝ V b (y 1-y 3)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg Γ)
    _≤|Γ| *(H*(variance (μ 0)+variance (μ 2)+
          ‖y 0-y 2‖*(‖(y 0+y 2)/2-b‖+‖y 0-y 2‖))+
        H*(variance (μ 1)+variance (μ 3)+
          ‖y 1-y 3‖*(‖(y 1+y 3)/2-b‖+‖y 1-y 3‖))):=
      mul_le_mul_of_nonneg_left (add_le_add (hPair 0 2) (hPair 1 3)) (abs_nonneg Γ)
    _=_:=by simp only [Fin.sum_univ_four,GeneralPairs.d₁,GeneralPairs.d₂,GeneralPairs.m₁,GeneralPairs.m₂];ring

end EulerLean.Patch.SourceGroupedImpulseRemainder
