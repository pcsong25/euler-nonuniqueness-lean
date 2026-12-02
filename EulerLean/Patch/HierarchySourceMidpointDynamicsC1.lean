import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Vortex.ConfigurationField

/-!
# Actual physical hierarchy midpoint/impulse dynamics

Source PDF p.33, (4.6). SAME original canonical-total/tag transport and
INITIAL finite partition/L1/Top/compact data produce actual centroid AC
and EVERY-interior jets. Genuine weighted cluster/remote integrability
precedes the finite signed identity. The physical Gamma_n cancels from
the true internal impulse sum, leaving half the epsilon-weighted REMOTE
velocity averages as the actual physical midpoint derivative.
No midpoint/centroid ODE, current partition/norm, carrier, zero impulse,
Taylor bound, concentration or action/defect budget is assumed.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceMidpointDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open Vortex.ConfigurationField
open scoped ENNReal Topology

def midpoint (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : Plane :=
  (1/2 : ℝ) • (centers μ 0 t+centers μ 1 t-centers μ 2 t-centers μ 3 t)

def remoteRate (μ : Fin 4 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  (1/2 : ℝ) • ∑ i, strength i • ∫ x : Plane, μ i t x • V t x

theorem midpoint_eq_signed_sum (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    midpoint μ t=(1/2 : ℝ) • ∑ i, strength i • centers μ i t := by
  simp [midpoint,Fin.sum_univ_four,strength,sub_eq_add_neg,add_assoc]

theorem midpoint_eq_offset (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    midpoint μ t=Vortex.midpointOffset (centers μ 0 t) (centers μ 1 t) (centers μ 2 t) (centers μ 3 t) := by
  change (1/2 : ℝ) • (centers μ 0 t+centers μ 1 t-centers μ 2 t-centers μ 3 t)=
    (centers μ 0 t+centers μ 1 t-centers μ 2 t-centers μ 3 t)/(2 : Plane)
  simp only [Complex.real_smul,div_eq_mul_inv]
  push_cast
  ring

theorem source_data {T q L : ℝ} (hT : 0 < T) {n N : ℕ} (hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ j, HasCompactSupport (μ₀ n j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let V := fun t => HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => μ k j t)
    let w := fun j => Scales.Gamma q L n*strength j
    AbsolutelyContinuousOnInterval (midpoint (μ n)) 0 T ∧
      ContDiffOn ℝ 1 (midpoint (μ n)) (Ioo 0 T) ∧
      ContinuousOn (remoteRate (μ n) V) (Icc 0 T) ∧
      Integrable (remoteRate (μ n) V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, Integrable (fun x : Plane => μ n i t x •
          canonicalVelocity (ClusterEnergy.vorticity w (fun j => μ n j t)) x) volume ∧
          Integrable (fun x : Plane => μ n i t x • V t x) volume) ∧
        (∑ i, strength i • ClusterImpulse.averagedField w (fun j => μ n j t) i)=0) ∧
      ∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt (midpoint (μ n)) (remoteRate (μ n) V t) t := by
  dsimp only
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => μ k j t)
  let w := fun j => Scales.Gamma q L n*strength j
  let u := fun t => canonicalVelocity (Ω t)
  have hCent (i : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN i) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hc i) (hμ i)
  have hAC : AbsolutelyContinuousOnInterval (midpoint (μ n)) 0 T :=
    ((((hCent 0).2.1.add (hCent 1).2.1).sub (hCent 2).2.1).sub (hCent 3).2.1).const_smul (1/2 : ℝ)
  have hC1 : ContDiffOn ℝ 1 (midpoint (μ n)) (Ioo 0 T) :=
    ((((hCent 0).2.2.2.2.add (hCent 1).2.2.2.2).sub (hCent 2).2.2.2.2).sub
      (hCent 3).2.2.2.2).const_smul (1/2 : ℝ)
  have hCurrent1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (h1 n hnN i) t ht).1
  have hCurrentT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN i) (hTop n hnN i) t ht).1
  have hRows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 4) :
      Integrable (fun x : Plane => μ n i t x • canonicalVelocity (ClusterEnergy.vorticity w (fun j => μ n j t)) x) volume ∧
      Integrable (fun x : Plane => μ n i t x • V t x) volume ∧
      centroidRate (μ n i) u t=ClusterImpulse.averagedField w (fun j => μ n j t) i+
        ∫ x : Plane, μ n i t x • V t x := by
    have hI := (ClusterImpulse.averagedField_eq_pair_sum w (fun j => μ n j t)
      (hCurrent1 t ht) (hCurrentT t ht) i).1
    have huI := (hCent i).2.2.1 t ht
    have hfield (x : Plane) : u t x=canonicalVelocity (ClusterEnergy.vorticity w (fun j => μ n j t)) x+V t x := by
      have hh := (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN strength hflow hΩtr
        μ μ₀ htr hInit h1 hTop t ht x).2.2
      change u t x-canonicalVelocity (ClusterEnergy.vorticity w (fun j => μ n j t)) x=V t x at hh
      rw [←hh]
      abel
    have heq (x : Plane) : μ n i t x • V t x=
        μ n i t x • u t x-μ n i t x • canonicalVelocity (ClusterEnergy.vorticity w (fun j => μ n j t)) x := by
      rw [hfield,smul_add]
      abel
    have hV := (huI.sub hI).congr (Eventually.of_forall (fun x => (heq x).symm))
    refine ⟨hI,hV,?_⟩
    change (∫ x : Plane, μ n i t x • u t x)=_
    simp_rw [hfield,smul_add]
    exact integral_add hI hV
  have hCancel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∑ i, strength i • ClusterImpulse.averagedField w (fun j => μ n j t) i)=0 := by
    have hh := ClusterImpulse.linear_impulse w (fun j => μ n j t) (hCurrent1 t ht) (hCurrentT t ht)
    simp_rw [ClusterImpulse.internalError_eq_average_sub_point w (fun j => μ n j t)
      (hCurrent1 t ht) (hCurrentT t ht),smul_sub] at hh
    rw [Finset.sum_sub_distrib,ClusterImpulse.point_linear_impulse,sub_zero] at hh
    have hFactor : Scales.Gamma q L n •
        (∑ i, strength i • ClusterImpulse.averagedField w (fun j => μ n j t) i)=0 := by
      simpa only [Finset.smul_sum,smul_smul,w] using hh
    exact (smul_eq_zero.mp hFactor).resolve_left (Scales.Gamma_pos q L n).ne'
  have hRate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (1/2 : ℝ) • (centroidRate (μ n 0) u t+centroidRate (μ n 1) u t-
        centroidRate (μ n 2) u t-centroidRate (μ n 3) u t)=remoteRate (μ n) V t := by
    have hh : (∑ i, strength i • centroidRate (μ n i) u t)=
        ∑ i, strength i • ∫ x : Plane, μ n i t x • V t x := by
      simp_rw [(hRows t ht _).2.2,smul_add]
      rw [Finset.sum_add_distrib,hCancel t ht,zero_add]
    have hExplicit : centroidRate (μ n 0) u t+centroidRate (μ n 1) u t-
        centroidRate (μ n 2) u t-centroidRate (μ n 3) u t=
        ∑ i, strength i • centroidRate (μ n i) u t := by
      simp [Fin.sum_univ_four,strength,sub_eq_add_neg,add_assoc]
    rw [hExplicit,hh]
    rfl
  have hRateC : ContinuousOn (remoteRate (μ n) V) (Icc (0 : ℝ) T) :=
    (((((hCent 0).1.add (hCent 1).1).sub (hCent 2).1).sub (hCent 3).1).const_smul (1/2 : ℝ)).congr
      (fun t ht => (hRate t ht).symm)
  refine ⟨hAC,hC1,hRateC,hRateC.integrableOn_compact isCompact_Icc,?_,?_⟩
  · intro t ht
    exact ⟨fun i => ⟨(hRows t ht i).1,(hRows t ht i).2.1⟩,hCancel t ht⟩
  · intro t ht
    have hd (i : Fin 4) := (hCent i).2.2.2.1 t ht
    have hh := ((((hd 0).add (hd 1)).sub (hd 2)).sub (hd 3)).const_smul (1/2 : ℝ)
    change HasDerivAt (midpoint (μ n)) ((1/2 : ℝ) • (centroidRate (μ n 0) u t+
      centroidRate (μ n 1) u t-centroidRate (μ n 2) u t-centroidRate (μ n 3) u t)) t at hh
    rw [hRate t (Ioo_subset_Icc_self ht)] at hh
    exact hh

end EulerLean.Patch.HierarchySourceMidpointDynamicsC1
