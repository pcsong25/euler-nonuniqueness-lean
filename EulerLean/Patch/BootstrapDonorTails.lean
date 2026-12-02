import EulerLean.Patch.BootstrapDonorImpulseGrowth
import EulerLean.Patch.BootstrapDonorSections
import EulerLean.Patch.PhysicalNeutralGradientTails

/-! The entire quiet upper field and the strictly deeper triggered tail in
(5.4). Each field is differentiated on its own material observation ball
and uses the original physical time in the generated dipoles. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorTails
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1 PhysicalNeutralGradientTails
open scoped ENNReal
variable {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

def impulseCoefficient (C:Constants) (r:Reference) : ℝ :=
  256*BootstrapDonorCost.coefficient C r*Real.exp 64

theorem deep_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H)
    (x:Plane) (hx:x∈Metric.closedBall (reference h 1 t+(R L n:Plane)) (2*C.δloc*R L n)) :
    DeepEstimate q L (impulseCoefficient C r) (BootstrapDonorCost.coefficient C r) t N n
      (canonicalTags h 1) x := by
  have hA:=(BootstrapDonorCost.coefficient_pos C r).le
  obtain ⟨hf,_,htag⟩:=on_unit h hg.1 1
  have hi (j:ℕ) (i:Fin 4):=disk_properties h 1 j i
  apply PhysicalNeutralGradientTails.deep hg.1 hL hg.2.1.1.1.le hg.2.1.1.2.1.le
    (by dsimp only [impulseCoefficient];positivity) hA hf (canonicalTags h 1) (initial h 1)
    (fun j _ i=>(htag j i).1) (fun j _ i=>(hi j i).1 1) (fun j _ i=>(hi j i).1 ⊤)
    (fun j _ i=>Eventually.of_forall (hi j i).2.1) (fun j _ i=>(hi j i).2.2.1)
    ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩ (reference h 1 t) x
    (fun _ hj i=>BootstrapChartMaterial.macro_carrier hg 1 ht hj i) hx
  · intro j hj
    have hh:=BootstrapDonorImpulse.growth_of_zero hg hzero hU hδ hArc hcone hL hScale 1
      (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht
    exact hh.trans_eq (by dsimp only [impulseCoefficient,BootstrapDonorImpulse.hessian];ring)
  · exact fun _ hj=>BootstrapDonorCost.all hg hU hδ hArc hcone 1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht

theorem deep (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H)
    (x:Plane) (hx:x∈Metric.closedBall (reference h 1 t+(R L n:Plane)) (2*C.δloc*R L n)) :
    DeepEstimate q L (impulseCoefficient C r) (BootstrapDonorCost.coefficient C r) t N n
      (canonicalTags h 1) x := by
  exact deep_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) hU hδ hArc hcone hL hScale ht x hx

theorem deep_after_entry (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (hn:n+1≤N) {tin:ℝ}
    (hout:outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H) :
    (∀j∈Finset.Ico (n+2) (N+1),∃te∈Icc (0:ℝ) tin,
      outgoing q L N j H C.hStar C.Rout (tags h)=some te ∧ inStage q L N j H C.hStar C.Rout (tags h) 1 .pair t) ∧
    DeepEstimate q L (impulseCoefficient C r) (BootstrapDonorCost.coefficient C r) t N n (canonicalTags h 1)
      (SourceRigidResidual.mean (fun i=>center (canonicalTags h 1 n i t))) := by
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hn hout).1.trans ht.1,ht.2⟩
  constructor
  · intro j hj
    obtain ⟨hj₁,hj₂⟩:=Finset.mem_Ico.mp hj
    obtain ⟨te,hte,he,hs⟩:=BootstrapDonorSections.deeper hg hout hn j (by omega) (Nat.le_of_lt_succ hj₂)
    exact ⟨te,hte,he,hs t ht.1⟩
  · have hc:=NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i=>center (canonicalTags h 1 n i t))
      (BootstrapArcMaterial.macro_centroid hg 1 htH ((Nat.le_succ n).trans hn))
    exact deep hg hp hU hδ hArc hcone hL hScale htH _ (Metric.closedBall_subset_closedBall
      (show C.δloc*R L n≤2*C.δloc*R L n by nlinarith only [mul_pos hg.2.1.1.1 (R_pos L n)]) hc)

theorem quiet (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (hn:n≤N) (ht:t∈Icc (0:ℝ) H)
    (hsize:2*d q L n≤C.δloc*R L n) : QuietEstimate q L t N n (canonicalTags h 0) := by
  let μ:=canonicalTags h 0
  let ε:=epsilon q L n
  have hε:0<ε:=epsilon_pos (L_pos_of_log_eight_le hL) q n
  obtain ⟨hf,_,htag⟩:=on_unit h hg.1 0
  have hi (j:ℕ) (i:Fin 4):=disk_properties h 0 j i
  obtain ⟨_,_,hUpper⟩:=HierarchyUpperMeanAffineC1.exists_bound
  have hfield:=hUpper hL hg.2.1.1.1.le hg.2.1.1.2.1.le hn hf μ (initial h 0) (fun j _ i=>(htag j i).1)
    (fun j _ i=>(hi j i).1 1) (fun j _ i=>(hi j i).1 ⊤) (fun j _ i=>Eventually.of_forall (hi j i).2.1)
    (fun j _ i=>(hi j i).2.2.1) t ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩ (reference h 0 t)
    (fun _ hj i=>BootstrapChartMaterial.macro_carrier hg 0 ht hj i) hsize
  have hI0:0 ≤ impulseConstant:=by dsimp only [impulseConstant];positivity
  have hC0:0≤costConstant:=by norm_num [costConstant]
  have hImp (j:ℕ) (hj:j∈Finset.Ico (n+1) (N+1)):=BootstrapDonorImpulse.on_chart_prefix hg hp hU hδ hArc hcone
    hL hScale 0 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht (fun _ _=>Or.inl rfl)
  have hCost (j:ℕ) (hj:j∈Finset.Ico (n+1) (N+1)) :
      groupedCost μ j t≤costConstant*((d q L j)^2+Gamma q L j*0):=by
    simpa only [costConstant,mul_zero,add_zero] using
      BootstrapDonorCost.chart hg hU hδ hArc hcone 0 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht (Or.inl rfl)
  obtain ⟨hI,hB⟩:=DeepNeutralTail.weights hg.1 hL hI0 hC0 ht.1 (le_refl (0:ℝ)) n n N
    (fun j=>‖impulse q L μ j t‖) (fun j=>groupedCost μ j t)
    (fun j hj=>(hImp j hj).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (mul_nonneg hI0 (Real.rpow_nonneg (h_pos L).le _))
        (Real.rpow_nonneg (R_pos L (j-1)).le _)))) hCost
  simp only [div_self (Gamma_pos q L (n+1)).ne',one_pow,div_self (Real.rpow_pos_of_pos (R_pos L n) _).ne',
    mul_one,zero_div,add_zero] at hI hB
  dsimp only [QuietEstimate]
  intro x hx
  obtain ⟨hC,hF,hH,hD,hD₂⟩:=hfield.2.2.2.1 x hx
  refine ⟨hC,hF,hH,(div_le_iff₀ hε).mpr ?_,(div_le_iff₀ hε).mpr ?_⟩
  · rw [mul_assoc (16:ℝ),mul_assoc (96:ℝ)] at hD
    apply hD.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num:(0:ℝ)≤16))
      (mul_le_mul_of_nonneg_left hB (by norm_num:(0:ℝ)≤96))).trans_eq
    dsimp only [ε];ring
  · rw [mul_assoc (96:ℝ),mul_assoc (768:ℝ)] at hD₂
    apply hD₂.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num:(0:ℝ)≤96))
      (mul_le_mul_of_nonneg_left hB (by norm_num:(0:ℝ)≤768))).trans_eq
    dsimp only [ε];ring

end EulerLean.Patch.BootstrapDonorTails
