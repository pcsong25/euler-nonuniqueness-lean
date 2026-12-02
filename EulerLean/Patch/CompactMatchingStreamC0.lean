import EulerLean.Patch.MovingRadialStreamC0
import EulerLean.Patch.SpatialScalarCutoff
import EulerLean.Foundation.ClosedTimeSpatialExtension
import EulerLean.Patch.ContinuousCompactExteriorExtension

/-!
# An ACTUAL compact stream matching the original closed-time local field

Only continuity of the actual center/field/spatial derivative through the
closed physical time slab, genuine smooth spatial slices and spatial
divergence zero are inputs. A PRIMARY continuous time clamp preserves
all original closed-slab values and actual spatial derivatives. The
proved moving radial primitive, with its base fixed before each spatial
derivative, is then multiplied by an actual compact scalar cutoff.

The SAME original field and its ACTUAL spatial derivative are recovered
on an open neighborhood of the entire smaller closed receiving tube,
when restricted to the physical slab. The constructed scalar has smooth
spatial slices, continuous actual spatial gradient/Hessian, genuine
compact support and ONE common compact spatial carrier for ALL times.
Source PDF pp.30--32,78--79,86. No temporal jet, joint time infinity,
Euler equation beyond the slab, prescribed stream, flow or field-
extension oracle is assumed. The cutoff curl away from the tube is kept.
-/

noncomputable section
namespace EulerLean.Patch.CompactMatchingStreamC0
open Set Filter Euler
open scoped Topology

theorem exists_compact_stream {T r R : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hRr : R < r)
    {b : ℝ → Plane} (hb : ContinuousOn b (Icc (0 : ℝ) T)) {V : ℝ × Plane → Plane}
    (hC : ContinuousOn V {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r})
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball (b t) r))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => V (p.1,x)) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r})
    (hdiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.ball (b t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0) :
    ∃ (P : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)) (B : Set Plane),
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact B ∧ (∀ t x, x ∉ B → P (t,x)=0) ∧ IsOpen N ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (b t) R, (t,x) ∈ N) ∧
      (∀ p ∈ N, p.1 ∈ Icc (0 : ℝ) T → p.2 ∈ Metric.ball (b p.1) r) ∧
      ∀ p ∈ N, p.1 ∈ Icc (0 : ℝ) T →
        StreamTestDerivatives.streamTest P p=V p ∧
        fderiv ℝ (fun x => StreamTestDerivatives.streamTest P (p.1,x)) p.2=
          fderiv ℝ (fun x => V (p.1,x)) p.2 := by
  let be := ClosedTimeSpatialExtension.extend hT b
  let Ve := ClosedTimeSpatialExtension.extendField hT V
  let S := {p : ℝ × Plane | p.2 ∈ Metric.ball (be p.1) r}
  have hbe : Continuous be := ClosedTimeSpatialExtension.continuous_extend hT hb
  have hS : IsOpen S := ClosedTimeSpatialExtension.isOpen_tube hT hb r
  have hCe : ContinuousOn Ve S := ClosedTimeSpatialExtension.continuousOn_extendField hT hC
  have hSe := ClosedTimeSpatialExtension.contDiffOn_slice hT hSlice
  have hGe : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => Ve (p.1,x)) p.2) S :=
    ClosedTimeSpatialExtension.continuousOn_extendField hT hG
  have hDive (p : ℝ × Plane) (hp : p ∈ S) :
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => Ve (p.1,y)) p.2).toLinearMap=0 :=
    hdiv (projIcc 0 T hT p.1) (projIcc 0 T hT p.1).property p.2 hp
  have hP := MovingRadialStreamC0.properties hbe hr hCe hSe hGe hDive
  let K := ClusterSupportTube.componentTube (fun _ : Unit => b) () T R
  have hK : IsCompact K := ContinuousCompactExteriorExtension.isCompact_componentTube () hb
  have hKS : K ⊆ S := by
    intro p hp
    have hm := (ClusterSupportTube.mem_componentTube_iff (fun _ : Unit => b) () T R p).mp hp
    have he : be p.1=b p.1 := ClosedTimeSpatialExtension.extend_eq hT b hm.1
    change p.2 ∈ Metric.ball (be p.1) r
    rw [he]
    exact (Metric.closedBall_subset_ball hRr) hm.2
  obtain ⟨P,N,hP0,hPs,hPD,hPH,hc,hPS,hN,hKN,hNS,hEq,hEqD,_,B,hB,hPB⟩ :=
    SpatialScalarCutoff.exists_extension hK hS hKS hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
  have heW : EqOn (StreamTestDerivatives.streamTest P) Ve N := by
    intro p hp
    change perp ((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (fun x => P (p.1,x)) p.2))=Ve p
    have hd : fderiv ℝ (fun x => P (p.1,x)) p.2=
        fderiv ℝ (fun x => MovingRadialStreamC0.stream Ve be (p.1,x)) p.2 := hEqD hp
    rw [hd]
    exact hP.2.2.2.2 p (hNS hp)
  have heDW := SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open hN heW
  refine ⟨P,N,B,hP0,hPs,hPD,hPH,hc,hB,hPB,hN,?_,?_,?_⟩
  · intro t ht x hx
    apply hKN
    exact (ClusterSupportTube.mem_componentTube_iff (fun _ : Unit => b) () T R (t,x)).mpr ⟨ht,hx⟩
  · intro p hp ht
    have he : be p.1=b p.1 := ClosedTimeSpatialExtension.extend_eq hT b ht
    have hm : p.2 ∈ Metric.ball (be p.1) r := hNS hp
    simpa only [he] using hm
  · intro p hp ht
    have he : Ve p=V p := ClosedTimeSpatialExtension.extendField_eq_on hT V ⟨ht,mem_univ _⟩
    refine ⟨(heW hp).trans he,?_⟩
    have hh := heDW hp
    simpa only [Ve,ClosedTimeSpatialExtension.extendField,projIcc_of_mem hT ht] using hh

end EulerLean.Patch.CompactMatchingStreamC0
