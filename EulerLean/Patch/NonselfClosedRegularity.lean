import EulerLean.Patch.NonselfClosedSpatialContinuity
import EulerLean.Patch.NonselfClosedDivCurl
import EulerLean.Patch.NonselfVelocityJetsC1

/-!
# Actual closed PHYSICAL spatial data and interior mixed regularity

Source PDF pp.30--32. The SAME original canonical RLF, initial tag norms
and honest stopped geometry derive ALL actual physical spatial jets C0
on the CLOSED time tube, including order zero. Genuine global spatial
translation of iterated Frechet derivatives identifies original physical
jets BEFORE continuity congruence. Only centroid C0 is used at the time
endpoints. True spatial infinity, actual closed-ball div/curl and actual
ALLjet joint C1 in the open time interval are proved conclusions, not
structure assumptions. No endpoint time jet or negative-time extension
is introduced; original signed remote and companion fields are retained.
-/

noncomputable section
namespace EulerLean.Patch.NonselfClosedRegularity
open Set Filter MeasureTheory Euler TransportMoment Euler.PlanarDivCurl Euler.PlanarConvection
open scoped ENNReal Topology

theorem regularity {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let b := centroid (μ n i)
    let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
    let Sclosed : Set (ℝ × Plane) := {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r}
    let Sopen := PhysicalMovingBallGradientC1.domain T r b
    ContDiffOn ℝ 1 V Sopen ∧
      (∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball (b t) r)) ∧
      (∀ ν : ℕ, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2) Sclosed) ∧
      (∀ ν : ℕ, ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2) Sopen) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (b t) r,
        DifferentiableAt ℝ (fun y => V (t,y)) x ∧
          divergenceMap (fderiv ℝ (fun y => V (t,y)) x)=0 ∧
          curlMap (fderiv ℝ (fun y => V (t,y)) x)=0 := by
  let b := centroid (μ n i)
  let V (t : ℝ) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t)
  let W (t : ℝ) (z : Plane) := V t (b t+z)
  let Sclosed : Set (ℝ × Plane) := {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r}
  have hOne (k : ℕ) (hk : k ≤ N) (j : Fin 4) := memLp_one_iff_integrable.mp (h1 k hk j)
  have hClosed := NonselfClosedSpatialContinuity.continuous_spatial_jets hT hL hδ hδmax hmargin
    q N n hnN i ε hr hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hlocal hsep hcarrier hCompCarrier
  have hOpen := NonselfVelocityJetsC1.all_orders hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hc hμ hlocal hsep hcarrier hCompCarrier
  have hDiv := NonselfClosedDivCurl.differentiable_div_curl hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hc hμ hlocal hsep hcarrier hCompCarrier
  have hCentroid := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN i) (hOne n hnN i) (hc n hnN i) (hμ n hnN i)
  have hb : ContinuousOn b (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hCentroid.2.1.continuousOn
  have hJetEq (ν : ℕ) (t : ℝ) (x : Plane) :
      iteratedFDeriv ℝ ν (W t) (x-b t)=iteratedFDeriv ℝ ν (V t) x := by
    simpa only [W,add_sub_cancel] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := V t) ν (b t) (x-b t)
  let F (p : ℝ × Plane) := (p.1,p.2-b p.1)
  have hF : ContinuousOn F Sclosed := continuousOn_fst.prodMk
    (continuousOn_snd.sub (hb.comp continuousOn_fst (fun _ hp => hp.1)))
  have hMap (p : ℝ × Plane) (hp : p ∈ Sclosed) : F p ∈ Icc (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r := by
    exact ⟨hp.1,by simpa only [F,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
  have hJets (ν : ℕ) : ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (V p.1) p.2) Sclosed := by
    have hh := (hClosed.2 ν).comp hF hMap
    apply hh.congr
    intro p hp
    exact (hJetEq ν p.1 p.2).symm
  have hSmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ContDiffOn ℝ (⊤ : ℕ∞) (V t) (Metric.ball (b t) r) := by
    have hMapSpace : MapsTo (fun x : Plane => x-b t) (Metric.ball (b t) r) (Metric.ball (0 : Plane) r) := by
      intro x hx
      simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hx
    have hh := (hClosed.1 t ht).comp (contDiffOn_id.sub (contDiffOn_const (c := b t))) hMapSpace
    apply hh.congr
    intro x hx
    change V t x=V t (b t+(x-b t))
    congr 1
    abel
  exact ⟨hOpen.1,hSmooth,hJets,hOpen.2.2,hDiv⟩

end EulerLean.Patch.NonselfClosedRegularity
