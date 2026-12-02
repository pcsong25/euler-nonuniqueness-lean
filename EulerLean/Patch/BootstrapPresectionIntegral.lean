import EulerLean.Patch.BootstrapPresectionFineJets

/-! Start the preliminary comparison at the original matching disks. Given
the coarser maximum's upper-right differential estimate, the two native
fine jets yield the inherited value at the actual donor outgoing option,
with the sharp Gronwall profile on every preceding closed subinterval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 BootstrapPresectionClock BootstrapReceiverEquation PresectionComparisonClock
open scoped Topology

def CoarseSlope {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (κ Λ A:ℝ) (n:ℕ)
    (Φ:Phases n) (G:Graphs n) (te:ℝ) : Prop :=
  let μ:=canonicalTags h
  let τ:=tau q L n
  let E:=fun w=>coordinateMaximum q L κ Λ μ n Φ G (τ*w)
  let W:=fun w=>PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (τ*w)
  ∀s∈Ioo (0:ℝ) (te/τ),∀δ>0,∀ᶠu:ℝ in 𝓝[>] 0,
    (E (s+u)-E s)/u≤A*(W s+epsilon q L n*source q L n s+(eta q L n)^2)+δ

theorem zero_origin {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    (h3:3≤q) (hm:BootstrapOriginalLowerData.Matching h n) : physical h n 0 0=0 := by
  have he:=BootstrapOriginalLowerData.axes_eq h3 hm (le_refl n)
  simp only [physical,time,mul_zero,add_zero,MaterialCombinedGeometricStop.physicalDifference,
    HierarchySourceCurrentWeightedDefectC1.unstable,he,sub_self]

theorem eventually_on_tracks {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hcs:C.cstar≤1) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    {κ:ℝ} (hκ:0<κ) (K:Parameters) (hK:K.valid κ) {D:ℝ} (hD:0≤D) :
    ∃A≥(1:ℝ),∀tol>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {Φ:Phases n} {G:Graphs n},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      PhaseData h n Φ te → Data h hκ K n te G → CoarseSlope h κ K.Λ D n Φ G te →
      let τ:=tau q L n
      let S:=te/τ
      let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n (canonicalTags h) Φ G
      W 0=0 ∧ (∀s∈Icc (0:ℝ) S,W (τ*s)/epsilon q L n≤A*Real.exp (A*s)*accumulated q L n s) ∧
      1≤Real.exp (A*S) ∧ Real.exp (A*S)<1+tol ∧ W te≤tol*epsilon q L n ∧
      |physical h n te 0|/epsilon q L n≤tol := by
  obtain ⟨F,hF,hfine⟩:=BootstrapPresectionFineJets.eventually_on_entry h3 hr hcs hu hδ ha hk hκ K hK
  let A:=F+D
  have hA:1≤A:=by dsimp only [A];linarith only [hF,hD]
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  have hτStar:=hK.2.2.2.2.2.2.2.2.1
  refine ⟨A,hA,?_⟩
  intro tol htol
  filter_upwards [eventually_scale_admissible h3,hfine,
    SourceComparisonShortClock.eventually_finite_schedule h3 hCs zero_lt_one,
    BootstrapCoarserClock.eventually_short h3 C B hCs hτStar,
    PresectionEntryEstimate.uniformly_small h3 hCs (zero_le_one.trans hA) htol] with L hl hFfine hshort hcoarse hbound
  intro H te N n hq h Φ G hg hz hmatch hn hd hΦ hG hDini
  let τ:=tau q L n
  let S:=te/τ
  let μ:=canonicalTags h
  let W:=PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G
  let E:=fun z=>coordinateMaximum q L κ K.Λ μ n Φ G (τ*z)
  obtain ⟨ht,hchart,hSchedule⟩:=schedule hg hl.1 hn hd
  have hS:S<1:=hshort.2.2 n (n+1) N (Nat.lt_succ_self n) te ht.1 hSchedule
  have hClock (j:Fin n):te/tau q L j≤K.τStar:=(hcoarse hg ht hchart j j.isLt te ⟨ht.1,le_rfl⟩).le
  obtain ⟨hZ,_,hW,hphys⟩:=tracks hg hl.1 hl.2 hu hδ hn hd hmatch hK hΦ hG hClock
  have h := hbound n N te κ K.Λ μ Φ G ht.1 hSchedule hW hZ fun s hs=>by
    let t:=τ*s
    let U:=W t+epsilon q L n*source q L n s+(eta q L n)^2
    have hτ:=tau_pos q L n
    have ht':t∈Ioo (0:ℝ) te:=⟨mul_pos hτ hs.1,by
      simpa only [t,S,mul_comm τ] using (lt_div_iff₀ hτ).mp hs.2⟩
    have hCl (j:Fin n):t/tau q L j≤K.τStar:=
      (div_le_div_of_nonneg_right ht'.2.le (tau_pos q L j).le).trans (hClock j)
    obtain ⟨w,v,hw,hv,hfineRow⟩:=hFfine hg hz hn hd hΦ hG ht' (hs.2.trans hS).le hCl
    refine ⟨w,v,D*U,hw,hv,hDini s hs,?_⟩
    change ‖w‖+‖v‖≤F*U at hfineRow
    change ‖w‖+‖v‖+D*U≤A*W t+A*(epsilon q L n*source q L n s+(eta q L n)^2)
    calc ‖w‖+‖v‖+D*U≤F*U+D*U:=by linarith only [hfineRow]
         _=A*W t+A*(epsilon q L n*source q L n s+(eta q L n)^2):=by dsimp only [A,U];ring
  refine ⟨hZ,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  rw [hphys]
  exact (div_le_iff₀ (epsilon_pos (L_pos_of_log_eight_le hl.1) q n)).mpr h.2.2.2.2

end EulerLean.Patch.BootstrapPresectionIntegral
