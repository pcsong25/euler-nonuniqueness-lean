import EulerLean.Euler.BoundedMaterialTagContinuity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Genuine continuity of actual tagged velocity averages

Source PDF67–68, the velocity-mean step of Corollary6.6. PRIMARY continuous
postcomposition on a compact time domain proves that an actual continuous
bilinear map preserves uniform convergence of TWO continuous paths. No
operator bound, uniform velocity error or velocity-mean limit is assumed.

The real L1 tag and planar L-infinity velocity classes are paired by the
actual primary Holder integral CLM. Genuine product integrability is proved
BEFORE the pairing is identified with its literal Bochner integral, using
actual AE representatives. This gives continuous finite and limiting
velocity averages and uniform convergence of the same raw integrals.

For disk tags, the final theorem DERIVES both required uniform path limits
from actual initial total-data L1/Lq convergence, q>=3, common finite
L1/Lq/top bounds, center convergence and SAME-flow exact tag transport.
The original velocities and tags are retained, including any per-time
null-set choices. No current tag norm/path, weighted integrability,
velocity convergence or mean-continuity certificate is supplied.

These are the genuine velocity averages that appear in the centroid rate.
Their identification with the actual centroid time derivative, and the
transverse-crossing consequence, remain separate source6.6 obligations.
No full named corollary or patch-evolution identification is claimed.
-/

noncomputable section
namespace EulerLean.Euler.TaggedVelocityContinuity
open Set Filter MeasureTheory Compactness
open scoped Topology ENNReal

lemma uniform_bilinear {Time A B C:Type*} [TopologicalSpace Time] [CompactSpace Time]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (L:A→L[ℝ]B→L[ℝ]C)
    {fn:ℕ→Time→A} {f:Time→A} {gn:ℕ→Time→B} {g:Time→B}
    (hfn:∀n,Continuous (fn n)) (hf:Continuous f) (hgn:∀n,Continuous (gn n)) (hg:Continuous g)
    (hF:TendstoUniformly fn f atTop) (hG:TendstoUniformly gn g atTop) :
    TendstoUniformly (fun n t↦L (fn n t) (gn n t)) (fun t↦L (f t) (g t)) atTop := by
  let F (n:ℕ):C(Time,A×B):=⟨fun t↦(fn n t,gn n t),(hfn n).prodMk (hgn n)⟩
  let H:C(Time,A×B):=⟨fun t↦(f t,g t),hf.prodMk hg⟩
  let P:C(A×B,C):=⟨fun p↦L p.1 p.2,L.continuous.comp continuous_fst |>.clm_apply continuous_snd⟩
  have hpair:TendstoUniformly (fun n t↦(fn n t,gn n t)) (fun t↦(f t,g t)) atTop := by
    intro U hU
    exact (tendsto_id.prodMk tendsto_id).eventually ((hF.prodMk hG) U hU)
  have hh:Tendsto F atTop (𝓝 H):=ContinuousMap.tendsto_iff_tendstoUniformly.mpr hpair
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (P.continuous_postcomp.tendsto H |>.comp hh)

lemma pairing_toLp {ρ:Plane→ℝ} {u:Plane→Plane} (hρ:MemLp ρ 1 volume) (hu:MemLp u ⊤ volume) :
    Integrable (fun x↦ρ x • u x) volume ∧
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]Plane→L[ℝ]Plane).lpPairing volume 1 ⊤
      (hρ.toLp ρ) (hu.toLp u)=∫x,ρ x • u x := by
  refine ⟨memLp_one_iff_integrable.mp (hu.smul hρ),?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hρ.coeFn_toLp,hu.coeFn_toLp] with x hx hy
  simp only [hx,hy,ContinuousLinearMap.lsmul_apply]

theorem continuous_mean {ρ:ℝ→Plane→ℝ} {u:ℝ→Plane→Plane}
    (hρ:StrongLpPath ρ 1 le_rfl volume) (hu:StrongLpPath u ⊤ le_top volume) :
    Continuous (fun t:Icc (0:ℝ) 1↦∫x,ρ t x • u t x) := by
  let L : Lp ℝ 1 (volume:Measure Plane) →L[ℝ] Lp Plane ⊤ (volume:Measure Plane) →L[ℝ] Plane :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]Plane→L[ℝ]Plane).lpPairing volume 1 ⊤
  have hc:= (L.continuous.comp hρ.continuous).clm_apply hu.continuous
  exact hc.congr (fun t↦(pairing_toLp (hρ.memLp t t.2) (hu.memLp t t.2)).2)

theorem uniform_means {ρn:ℕ→ℝ→Plane→ℝ} {ρ:ℝ→Plane→ℝ}
    {un:ℕ→ℝ→Plane→Plane} {u:ℝ→Plane→Plane}
    (hρ:UniformStrongLpConvergence ρn ρ 1 le_rfl volume)
    (hu:UniformStrongLpConvergence un u ⊤ le_top volume) :
    (∀n t,t∈Icc (0:ℝ) 1→Integrable (fun x↦ρn n t x • un n t x) volume) ∧
    (∀t,t∈Icc (0:ℝ) 1→Integrable (fun x↦ρ t x • u t x) volume) ∧
    Continuous (fun t:Icc (0:ℝ) 1↦∫x,ρ t x • u t x) ∧
    TendstoUniformlyOn (fun n t↦∫x,ρn n t x • un n t x) (fun t↦∫x,ρ t x • u t x)
      atTop (Icc (0:ℝ) 1) := by
  let L : Lp ℝ 1 (volume:Measure Plane) →L[ℝ] Lp Plane ⊤ (volume:Measure Plane) →L[ℝ] Plane :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]Plane→L[ℝ]Plane).lpPairing volume 1 ⊤
  have hn (n:ℕ) (t:Icc (0:ℝ) 1) := pairing_toLp ((hρ.sequence_path n).memLp t t.2)
    ((hu.sequence_path n).memLp t t.2)
  have ht (t:Icc (0:ℝ) 1) := pairing_toLp (hρ.limit_path.memLp t t.2) (hu.limit_path.memLp t t.2)
  have hc:= (L.continuous.comp hρ.limit_path.continuous).clm_apply hu.limit_path.continuous
  have he:=uniform_bilinear L (fun n↦(hρ.sequence_path n).continuous) hρ.limit_path.continuous
    (fun n↦(hu.sequence_path n).continuous) hu.limit_path.continuous hρ.tendstoUniformly hu.tendstoUniformly
  refine ⟨fun n t htt↦(hn n ⟨t,htt⟩).1,fun t htt↦(ht ⟨t,htt⟩).1,?_,?_⟩
  · exact hc.congr (fun t↦(ht t).2)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp he) ε hε] with n hnε
    intro t htt
    have hh:=hnε (⟨t,htt⟩:Icc (0:ℝ) 1)
    dsimp only [L] at hh
    rw [(hn n ⟨t,htt⟩).2,(ht ⟨t,htt⟩).2] at hh
    exact hh

theorem actual_disk_means {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn:ℕ→Plane} {c:Plane} (hc:Tendsto cn atTop (𝓝 c)) {η:ℝ} (hη:0<η)
    {μn:ℕ→ℝ→Plane→ℝ} {μ:ℝ→Plane→ℝ}
    (htn:∀n,Flow.ExactTransport (μn n) (Patch.TranslatedDiskLp.density η (cn n)) (e n).flow)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) target.flow) :
    (∀n t,t∈Icc (0:ℝ) 1→Integrable (fun x↦μn n t x • (e n).velocity t x) volume) ∧
    (∀t,t∈Icc (0:ℝ) 1→Integrable (fun x↦μ t x • target.velocity t x) volume) ∧
    (∀n,Continuous (fun t:Icc (0:ℝ) 1↦∫x,μn n t x • (e n).velocity t x)) ∧
    Continuous (fun t:Icc (0:ℝ) 1↦∫x,μ t x • target.velocity t x) ∧
    TendstoUniformlyOn (fun n t↦∫x,μn n t x • (e n).velocity t x)
      (fun t↦∫x,μ t x • target.velocity t x) atTop (Icc (0:ℝ) 1) := by
  have htag := (BoundedMaterialTagContinuity.actual_disk_tags hq e hTop hsupport hM hL target hνTop hcν
    hInit1 hInitq hc hη htn ht).1
  have hvel := (BoundedDataContinuity.whole_sequence hq e hTop hsupport hM target hνTop hcν hInit1 hInitq).2.2
  have hh := uniform_means htag hvel
  exact ⟨hh.1,hh.2.1,fun n↦continuous_mean (htag.sequence_path n) (hvel.sequence_path n),hh.2.2⟩

end EulerLean.Euler.TaggedVelocityContinuity
