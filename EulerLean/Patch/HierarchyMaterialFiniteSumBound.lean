import EulerLean.Patch.HierarchyMaterialFiniteRate

/-!
# The exact three-summand finite material bound

Frozen source PDF pp.30--32, FIRST inequality (4.3). This exposes the
original self, nonself-speed and remote-gradient sum BEFORE its scalar
hierarchy estimate. All four signed components and an arbitrary observed
point set P are retained, including actual companion patch fields.
Original D2K rows are genuinely L1 before the finite norm inequality.

This is a current-slice original integral estimate. Actual transport
identifies it with a material Jacobian only through the existing separate
interior-time producer. No endpoint jet, norm oracle, new geometric
hypothesis, stopped-family construction or full Lemma4.2 is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMaterialFiniteSumBound
open Set MeasureTheory Euler
open scoped ENNReal

def sourceSum (q L : ℝ) (N n : ℕ) : ℝ :=
  ∑ k∈(Finset.range (N+1)).erase n,
    (Scales.Gamma q L k^2/(max (Scales.R L n) (Scales.R L k))^4+
    Scales.Gamma q L k*(Scales.Gamma q L n/Scales.d q L n+
      Scales.Gamma q L k/Scales.d q L k)/(max (Scales.R L n) (Scales.R L k))^3+
    Scales.h L^Scales.beta q*Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2)

theorem bound {q L δ c : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hScale : Real.log 2≤3*Scales.alpha q*L) (hδ : 0≤δ) (hδmax : δ≤1/64)
    (hc : 0<c) (hc1 : c≤1) {n N : ℕ} (hnN : n≤N)
    (ε : Fin 4→ℝ) (hε : ∀ j,|ε j|=1) (μ : ℕ→Fin 4→Plane→ℝ)
    (b : Fin 4→Plane) (P : Finset (Fin 4)) (i : Fin 4) (Z x : Plane)
    (h1 : ∀ j≤N,∀ a,MemLp (μ j a) 1 volume) (hTop : ∀ j≤N,∀ a,MemLp (μ j a) ⊤ volume)
    (hpos : ∀ j≤N,∀ a,∀ᵐ y ∂(volume:Measure Plane),0≤μ j a y)
    (hmass : ∀ j≤N,∀ a,(∫ y:Plane,μ j a y)=1)
    (hcarrier : ∀ j≤N,∀ a,∀ᵐ y ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a y=0)
    (hbi : b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx : x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint : ∀ j∈P.erase i,c*Scales.d q L n≤‖b i-b j‖)
    (hpatch : ∀ j∈Finset.univ\P,∀ᵐ y ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame : ∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      ∀ᵐ y ∂(volume:Measure Plane),μ k l y≠0→
        ∀ j∈Finset.univ.erase l,∀ᵐ z ∂(volume:Measure Plane),
          μ k j z≠0→c*Scales.d q L k≤‖y-z‖) :
    (∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      Integrable (ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
        x (FrozenComponentVelocity.physical q L N n ε μ b P i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ‖HierarchyMaterialFiniteRate.rate q L N n ε μ b P i x‖≤(8192/c)*sourceSum q L N n ∧
      sourceSum q L N n≤16*Scales.h L^(2*Scales.beta q-1) := by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  let F:ℕ→ℝ:=fun k=>
    Scales.Gamma q L k^2/(max (Scales.R L n) (Scales.R L k))^4+
    Scales.Gamma q L k*(Scales.Gamma q L n/Scales.d q L n+
      Scales.Gamma q L k/Scales.d q L k)/(max (Scales.R L n) (Scales.R L k))^3+
    Scales.h L^Scales.beta q*Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2
  have hSingle (k:ℕ) (hk:k∈s) (l:Fin 4):=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    exact HierarchyMaterialSingleRate.bound hq hL hScale hδ hδmax hc hc1 hnN hkN
      (Finset.mem_erase.mp hk).1.symm ε hε μ b P i l Z x h1 hTop hpos hmass hcarrier
      hbi hx hpoint hpatch (hsame k hk l)
  let v:ℕ→Fin 4→Plane→L[ℝ]Plane:=fun k l=>
    ∫ y:Plane,ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
      x (FrozenComponentVelocity.physical q L N n ε μ b P i)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)) y
  have hv : ∀ k∈s,∀ l,‖v k l‖≤(2048/c)*F k:=fun k hk l=>(hSingle k hk l).2
  refine ⟨fun k hk l=>(hSingle k hk l).1,?_,?_⟩
  · change ‖∑ k∈s,∑ l:Fin 4,v k l‖≤_
    calc
      _ ≤ 4*∑ k∈s,(2048/c)*F k:=HierarchyExteriorHessian.norm_four_sum_le s v _ hv
      _ = (8192/c)*sourceSum q L N n:=by
        rw [←Finset.mul_sum]
        dsimp only [sourceSum,s,F]
        ring
  · simpa only [sourceSum,MaterialExteriorHierarchySums.sourceSpeed] using
      (MaterialExteriorHierarchySums.material_rhs_sum_le hq hL hScale hnN)

end EulerLean.Patch.HierarchyMaterialFiniteSumBound
