import EulerLean.Patch.BootstrapInitialChart

/-! Common prescribed lower disks at physical time zero in Proposition 5.1.
Each lower level can have its own real initial angle and physical centroid. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOriginalLowerData
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial HierarchySourceCurrentWeightedDefectC1
variable {q L : ℝ} {N : ℕ} {hq : 1<q}

/-- The two canonical histories have exactly the same labeled initial disk centers through `n`. -/
def Matching (h : Pair q L N hq) (n : ℕ) : Prop :=
  ∀ j≤n, h.initialCenters 1 j = h.initialCenters 0 j

/-- The printed common initial lower configurations and reference box on p. 39. -/
def Data (h : Pair q L N hq) (P : ℝ) (n : ℕ) : Prop :=
  Matching h n ∧ ∀ j≤n, ∃ u φ : ℝ, |u|≤P*ReferenceBox.width q L j ∧
    axes q L j (tags h 1) 0 = FullChartSmooth.inverseTuple ((1,u,0),(φ,0))

theorem axes_zero (h : Pair q L N hq) (h3 : 3≤q) (b : Fin 2) (j : ℕ) :
    axes q L j (tags h b) 0 = CenteredChart.axesCLM (fun i=>(d q L j)⁻¹ • h.initialCenters b j i) := by
  unfold axes
  congr 1
  funext i
  rw [BootstrapFiniteSections.normalized_center h h3 b j i (by simp)]
  change (d q L j)⁻¹ • centers h b j 0 i = _
  rw [BootstrapInitialSections.centers_zero]

theorem axes_eq {h : Pair q L N hq} {n j : ℕ} (h3 : 3≤q) (hm : Matching h n) (hj : j≤n) :
    axes q L j (tags h 1) 0 = axes q L j (tags h 0) 0 := by
  rw [axes_zero h h3 1 j,axes_zero h h3 0 j,hm j hj]

theorem chart_at {h : Pair q L N hq} {P : ℝ} {n j : ℕ} (h3 : 3≤q) (hd : Data h P n) (hj : j≤n) :
    ∃ u φ : ℝ, |u|≤P*ReferenceBox.width q L j ∧ ∀ b : Fin 2,
      axes q L j (tags h b) 0 = FullChartSmooth.inverseTuple ((1,u,0),(φ,0)) := by
  obtain ⟨u,φ,hu,he⟩:=hd.2 j hj
  refine ⟨u,φ,hu,?_⟩
  intro b
  fin_cases b
  · exact (axes_eq h3 hd.1 hj).symm.trans he
  · exact he

theorem of_prepared {h : Pair q L N hq} {P ψ : ℝ} {v : VortexState} {n : ℕ}
    (h3 : 3≤q) (hp : Prepared h P v ψ) (hn : n<N) : Data h P n := by
  refine ⟨fun j hj=>funext (prepared_lower_centers hp (hj.trans_lt hn)),?_⟩
  intro j hj
  have hjN:=hj.trans_lt hn
  obtain ⟨u,hu,he⟩:=BootstrapInitialChart.prepared_axes hp h3 1 hjN.le (Or.inr hjN)
  exact ⟨u,0,hu,he⟩

/-- Undoing the normalized actual axes recovers the prescribed disk centers about their
own physical four-centroid mean, uniformly over every real lift of the initial angle. -/
theorem centers_from_axes (h : Pair q L N hq) (h3 : 3≤q) (mode : Fin 2) (n : ℕ) {u φ : ℝ}
    (haxes : axes q L n (tags h mode) 0 = FullChartSmooth.inverseTuple ((1,u,0),(φ,0))) :
    let z:=h.initialCenters mode n
    ∀ i : Fin 4, z i = centroid (z 0) (z 1) (z 2) (z 3) + d q L n • CenteredGeometry.configuration 1 u 0 φ 0 i := by
  let z:=h.initialCenters mode n
  let ρ:=d q L n
  let y:=fun i=>ρ⁻¹ • z i
  let m:=centroid (y 0) (y 1) (y 2) (y 3)
  have hρ:ρ≠0:=(d_pos q L n).ne'
  have ha:CenteredChart.axesCLM y=FullChartSmooth.inverseTuple ((1,u,0),(φ,0)):=
    (axes_zero h h3 mode n).symm.trans haxes
  have hm:ρ • m=centroid (z 0) (z 1) (z 2) (z 3):=by
    have he:m=ρ⁻¹ • centroid (z 0) (z 1) (z 2) (z 3):=by
      dsimp only [m,y,centroid]
      simp only [Complex.real_smul]
      ring
    rw [he,smul_smul,mul_inv_cancel₀ hρ,one_smul]
  change ∀ i : Fin 4, z i=centroid (z 0) (z 1) (z 2) (z 3)+ρ • CenteredGeometry.configuration 1 u 0 φ 0 i
  intro i
  have hr:=congrFun (OffsetErrors.configuration_reconstruction y) i
  change m + CenteredGeometry.points (CenteredChart.axesCLM y).2 (CenteredChart.axesCLM y).1.1
    (CenteredChart.axesCLM y).1.2 i = y i at hr
  rw [ha] at hr
  change m + CenteredGeometry.configuration 1 u 0 φ 0 i = y i at hr
  have hrec:=congrArg (fun w:Plane=>ρ • w) hr
  simp only [smul_add,hm,y,smul_smul,mul_inv_cancel₀ hρ,one_smul] at hrec
  exact hrec.symm

theorem chart_disks (h : Pair q L N hq) (h3 : 3≤q) (mode : Fin 2) (n : ℕ) {u φ : ℝ}
    (haxes : axes q L n (tags h mode) 0 = FullChartSmooth.inverseTuple ((1,u,0),(φ,0))) :
    ∃ c : Plane, ∀ i : Fin 4, initial h mode n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (a q L n)
      (c+d q L n • CenteredGeometry.configuration 1 u 0 φ 0 i) := by
  let z:=h.initialCenters mode n
  refine ⟨centroid (z 0) (z 1) (z 2) (z 3),?_⟩
  intro i
  apply Eventually.of_forall
  intro x
  simp only [initial,centers_from_axes h h3 mode n haxes i,TranslatedDiskLp.density,
    InitialClusterEnergy.translatedDensity,sub_eq_add_neg,z]

end EulerLean.Patch.BootstrapOriginalLowerData
