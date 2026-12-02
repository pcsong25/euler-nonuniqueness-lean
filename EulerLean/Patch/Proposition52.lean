import EulerLean.Patch.BootstrapUpperGradientDifference
import EulerLean.Patch.BootstrapAdjacentMomentOrigin
import EulerLean.Patch.BootstrapImpulseMajorant

/-! Proposition 5.2, pp. 40–45. The fixed adjacent donor and the two
physical upper fields are observed on the same stopped interval. The
original-time impulse and the receiver-clock expansion are both retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapAdjacentLine SourceNormalizationJetsC1 HierarchyQuietSelectedNeutralUpperC1

namespace Proposition52
variable {q L:ℝ} {N:ℕ} {hq:1<q}

def Impulses (h:Pair q L N hq) (C:Constants) (r:Reference) (H:ℝ) : Prop :=
  ∀b:Fin 2,∀j≤N,let Γ:=Gamma q L j
    let I:=impulse q L (canonicalTags h b) j
    let A:=BootstrapDonorCost.coefficient C r*Real.exp 64
    I 0=0 ∧ ∀t∈Icc (0:ℝ) H,
      let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>canonicalTags h b j i t)
      let cost:=Γ*(d q L j)^2*t+Γ^2*t^2
      Integrable (fun x:Plane=>ω x • x) volume ∧ I t=Γ • signedImpulse (centers h b j t) ∧
      BootstrapImpulseMajorant.Bound h C b j t (BootstrapDonorImpulse.hessian q L j) ∧
      ‖I t‖≤A*BootstrapDonorImpulse.hessian q L j*cost ∧
      ∀M₂≥(0:ℝ),BootstrapImpulseMajorant.Bound h C b j t M₂ → ‖I t‖≤A*M₂*cost

def At {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq} {H:ℝ}
    (hg:Regime C B r h H) (k:ℕ) (tin S A:ℝ) : Prop :=
  let n:=k+1
  let dR:=d q L k
  let τ:=tau q L k
  let ρ:=timeRatio q L k
  let s₀:=tin/τ
  let ζ:=BootstrapAdjacentGrowth.error hg n tin
  let E:=ζ+(eta q L n)^2
  let θ:=Complex.arg (hg.2.2.choose n*r.baseDirection:Circle)
  (∀j∈Finset.Ico (n+1) (N+1),∃te∈Icc (0:ℝ) tin,
    outgoing q L N j H C.hStar C.Rout (tags h)=some te ∧
      ∀t∈Icc tin H,inStage q L N j H C.hStar C.Rout (tags h) 1 .pair t) ∧
    ∀s∈Icc (0:ℝ) S,let t:=time tin τ s
      let m:=fun b=>mean h b k t
      let radius:=r.Cstar*dR
      t=τ*(s₀+s) ∧ time tin (tau q L n) (s/ρ)=t ∧
      BootstrapUpperGradientDifference.Expansion h r k t s₀ s θ E A (m 1) (m 0) ∧
      (∀XT∈Metric.closedBall (m 1) radius,∀XQ∈Metric.closedBall (m 0) radius,
        BootstrapUpperGradientDifference.Expansion h r k t s₀ s θ E A XT XQ) ∧
      ∀X∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k),
        BootstrapAdjacentMomentOrigin.Change h C r k tin (s/ρ) X

end Proposition52

/-- The original full-age impulse and matched-reference gradient estimates in Proposition 5.2,
assuming both physical histories have zero signed first moment at initial time. -/
theorem proposition_5_2_of_zero {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (r:Reference) :
    ∃ A≥(1:ℝ),∃ ζ₀>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {h:Pair q L N hq} {H:ℝ}, (hg:Regime C B r h H) → BootstrapDonorImpulse.InitiallyZero h →
      Proposition52.Impulses h C r H ∧ ∀k<N,∀{tin S:ℝ},
        outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
        BootstrapAdjacentGrowth.error hg (k+1) tin≤ζ₀ → 0≤S → tin+tau q L k*S≤H →
        Proposition52.At hg k tin S A := by
  obtain ⟨A,hA,za,ha,hgrad⟩:=BootstrapUpperGradientDifference.exists_bound_of_zero h3 C hC hK hU hδ hArc hcone
    r |r.Cstar| (abs_nonneg _)
  obtain ⟨zo,ho,horigin⟩:=BootstrapAdjacentMomentOrigin.eventually_change_of_zero h3 C hC hK hU hδ hArc hcone
  refine ⟨A,hA,min za zo,lt_min ha ho,?_⟩
  filter_upwards [hgrad,horigin,eventually_scale_admissible h3] with L hgrad horigin hl
  intro N hq B h H hg hzero
  constructor
  · intro b j hj
    dsimp only
    refine ⟨hzero b j hj,?_⟩
    intro t ht
    have hI:=BootstrapDonorImpulse.physical hg b hj ht
    exact ⟨hI.1,hI.2,BootstrapImpulseMajorant.explicit_bound hg hl.1 b hj ht,
      BootstrapDonorImpulse.growth_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2 b hj ht,
      fun _ hM₂ hb=>BootstrapImpulseMajorant.growth_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2 b hj ht hM₂ hb⟩
  intro k hk tin S hout herr hS hend
  let n:=k+1
  let τ:=tau q L k
  let τD:=tau q L n
  let ρ:=timeRatio q L k
  have hτ:0<τ:=tau_pos q L k
  have hτD:0<τD:=tau_pos q L n
  have hρ:0<ρ:=timeRatio_pos q L k
  have htime (s:ℝ):time tin τD (s/ρ)=time tin τ s:=by
    change tin+τD*(s/(τD/τ))=tin+τ*s
    field_simp
  have h_end:tin+τD*(S/ρ)≤H:=(htime S).le.trans hend
  have hGrad:=hgrad hg hzero hk hout (div_nonneg hS hρ.le) h_end (herr.trans (min_le_left _ _))
  have hOrigin:=horigin hg hzero hk hout (div_nonneg hS hρ.le) h_end (herr.trans (min_le_right _ _))
  have hCstar:0<r.Cstar:=hg.2.1.2.2.2.2.1
  rw [abs_of_pos hCstar] at hGrad
  constructor
  · intro j hj
    obtain ⟨hj1,hj2⟩:=Finset.mem_Ico.mp hj
    obtain ⟨te,hte,hout',hs⟩:=BootstrapDonorSections.deeper hg hout hk j (by omega) (Nat.le_of_lt_succ hj2)
    exact ⟨te,hte,hout',fun _ ht=>hs _ ht.1⟩
  intro s hs
  have hn:s/ρ∈Icc (0:ℝ) (S/ρ):=⟨div_nonneg hs.1 hρ.le,div_le_div_of_nonneg_right hs.2 hρ.le⟩
  have he:=hGrad (s/ρ) hn
  have ho:=hOrigin (s/ρ) hn
  dsimp only at he
  rw [htime,mul_div_cancel₀ _ hρ.ne'] at he
  rw [htime] at ho
  have hball:0≤r.Cstar*d q L k:=mul_nonneg hCstar.le (d_pos q L k).le
  exact ⟨by change tin+τ*s=τ*(tin/τ+s);field_simp,htime s,
    he _ (Metric.mem_closedBall_self hball) _ (Metric.mem_closedBall_self hball),he,ho⟩

theorem proposition_5_2 {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (r:Reference) :
    ∃ A≥(1:ℝ),∃ ζ₀>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {h:Pair q L N hq} {H P ψ:ℝ} {w:VortexState}, (hg:Regime C B r h H) → Prepared h P w ψ →
      Proposition52.Impulses h C r H ∧ ∀k<N,∀{tin S:ℝ},
        outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
        BootstrapAdjacentGrowth.error hg (k+1) tin≤ζ₀ → 0≤S → tin+tau q L k*S≤H →
        Proposition52.At hg k tin S A := by
  obtain ⟨A,hA,z₀,hz,hall⟩:=proposition_5_2_of_zero h3 C hC hK hU hδ hArc hcone r
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hall] with L applied
  intro N hq B h H P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch
