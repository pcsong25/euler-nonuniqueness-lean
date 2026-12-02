import EulerLean.Patch.BootstrapCoarserGraphHistory
import EulerLean.Patch.BootstrapNativeParameterJets

/-! The graph grown from physical time zero represents the stored disk.
Uniqueness of its Fourier coefficients identifies it with every retained
comparison graph on the common part of the two histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserGraphIdentification
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapCoarserGraphHistory
open WeightedWienerSpace CircularMultiplier SourceNormalizationJetsC1 BootstrapRegimeComparison
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal Topology
variable {q L κ t T:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {hκ:0<κ}
variable {K:Parameters} {G:Graphs n}

theorem eventually_cap {q J:ℝ} (h3:3≤q) (hJ:0≤J) :
    ∀ᶠ L:ℝ in atTop,∀j:ℕ,J*(eta q L j)^2≤1/1024 := by
  have ht:=((SourceEtaSmall.etaStar_tendsto h3).pow 2).const_mul J
  have ht':Tendsto (fun L:ℝ=>J*(etaStar q L)^2) atTop (𝓝 0):=by simpa using ht
  filter_upwards [ht'.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/1024)),eventually_ge_atTop (0:ℝ)]
    with L he hl
  intro j
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eta_pos q L j).le
    (SourceEtaSmall.eta_le_etaStar h3 hl j) 2) hJ).trans he.le

theorem profile (h3:3≤q) (hg:Data h hκ K n T G) (ht:t∈Icc (0:ℝ) T) (ht1:t≤1)
    (j:Fin n) (hcap:K.J*(eta q L j)^2≤1/1024) (hshort:t/tau q L j≤K.τStar)
    (i:Fin 4) (mode:Fin 2) :
    let s:=t/tau q L j
    let g:=G j i mode (s/(eta q L j)^2)
    let f:=coefficients (weight (κ/4) 1) g
    let μ:=tags h mode j i t
    WienerIntrinsicProfile.Represents (a q L j) μ (κ/4) (center μ) g ∧
      Summable (fun m:ℤ=>weight (κ-K.Λ*s) 1 m*‖f m‖) ∧
      wienerNorm (κ-K.Λ*s) 1 f≤K.Cg*(eta q L j)^2 := by
  let τ:=tau q L j
  let s:=t/τ
  have hτ:=tau_pos q L j
  have hs:s∈Icc (0:ℝ) (min (T/τ) K.τStar):=⟨div_nonneg ht.1 hτ.le,
    le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) hshort⟩
  have htime:time 0 (tau q L j) s=t:=by
    simp only [time,s,τ,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hdon:=(hg.1.1.1 j i).1
  have he:=hdon.1 mode
  have hp:=WienerEvolutionPhysicalFieldDifference.physical_data_of_evolution (d_pos q L j)
    (eta_pos q L j) hκ hcap he ⟨s,hs⟩
  have hm:=(on_unit h h3 mode).2.2 j i
  have heq:=hm.2.2 t ⟨ht.1,ht1⟩
  have hb:center (canonicalTags h mode j i t)=center (tags h mode j i t):=
    integral_congr_ae (heq.mono fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  have hprof:=hp.2.2.2.2.2.2.2.1
  simp only [htime] at hprof
  have hsum:=(he.2.2.2.2.2.2.2 ⟨s,hs⟩).2.2.2.2.1
  have hn:=hdon.2.2.2.2.2.2 mode s hs
  refine ⟨⟨div_nonneg hκ.le (by norm_num),hp.2.2.2.1,hp.2.1,hp.1,?_⟩,hsum,?_⟩
  · rw [←hb]
    exact heq.symm.trans hprof
  · exact (le_add_of_nonneg_right (RegularLogRemainderDifference.wienerNorm_nonneg _ _ _)).trans hn

theorem identify (h3:3≤q) (hg:Data h hκ K n T G) (ht:t∈Icc (0:ℝ) T) (ht1:t≤1)
    {B:BootstrapRegimeComparison.Constants} (hw:B.κ=κ) {G₁:Graphs n} (hG₁:GraphData B h n G₁ t)
    (j:Fin n) (hcap:K.J*(eta q L j)^2≤1/1024) (hshort:t/tau q L j≤K.τStar)
    (i:Fin 4) (mode:Fin 2) :
    let v:=(t/tau q L j)/(eta q L j)^2
    G j i mode v=G₁ j i mode v := by
  have he:=WienerIntrinsicProfile.modes_eq (a_pos q L j) (profile h3 hg ht ht1 j hcap hshort i mode).1
  have hf:=graph_coefficients hG₁ j i mode
  rw [hw] at hf
  exact WeightedWienerAlgebra.coefficients_injective (weight_pos (κ/4) 1) (he.symm.trans hf)

theorem maximum_eq (h3:3≤q) (hg:Data h hκ K n T G) (ht:t∈Icc (0:ℝ) T) (ht1:t≤1)
    {B:BootstrapRegimeComparison.Constants} (hw:B.κ=κ) {G₁:Graphs n} (hG₁:GraphData B h n G₁ t)
    (hcap:∀j:Fin n,K.J*(eta q L j)^2≤1/1024) (hshort:∀j:Fin n,t/tau q L j≤K.τStar)
    (Φ:Phases n) (Λ:ℝ) :
    coordinateMaximum q L κ Λ (canonicalTags h) n Φ G t =
      coordinateMaximum q L B.κ Λ (tags h) n Φ G₁ t := by
  have he (j:Fin n) := identify h3 hg ht ht1 hw hG₁ j (hcap j) (hshort j)
  have htU:t∈Icc (0:ℝ) 1:=⟨ht.1,ht1⟩
  have hc (mode:Fin 2) (j:ℕ) (i:Fin 4):center (canonicalTags h mode j i t)=center (tags h mode j i t):=
    integral_congr_ae (((on_unit h h3 mode).2.2 j i).2.2 t htU |>.mono
      fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  simp only [coordinateMaximum,hw,hc,he,BootstrapCoarserParameterFlow.parameters_eq h h3 htU]

end EulerLean.Patch.BootstrapCoarserGraphIdentification
