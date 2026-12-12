import ComplexWeierstrass.BoundaryNorm

/-! Uniform finite-scale shears on the critical line, outside an arbitrarily small set of phases. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Slicing

def perturb (c u : ℂ) (n : ℕ) (p : Param) :=
  complexPhaseOrbit c (‖c‖^n • ((p.1/2) • u))

theorem perturb_cont (c u : ℂ) (n : ℕ) : Continuous (perturb c u n) :=
  (cont_orbit c).comp (by fun_prop : Continuous (fun p : Param => ‖c‖^n • ((p.1/2) • u)))

theorem shear_eq (c u : ℂ) (V : PhaseTorus) (n : ℕ) (x : ℝ) (p : Param) {r : ℝ}
    (pr : 0 < r) :
    ‖c‖^n • (x • splitC (slope V c ((p.1/2) • u) n)) =
      r • (p.1 • (x • vector V c u n r)) := by
  rw [slope_smul]
  have h (z : ℂ) (s : ℝ) : splitC ((s:ℂ)*z) = s • splitC z := by simp [splitC]
  rw [h,vector]
  simp only [smul_smul]
  congr 1
  field_simp

def ShearAt (b l : ℝ) (V : PhaseTorus) (Z : Plane) (act : Param → PhaseTorus)
    (r ε : ℝ) : Prop :=
  ∀ p : Param, ‖p‖ ≤ 2 → ∀ x ∈ Icc (0:ℝ) 1,
    dist (planar b l (V + act p) x)
      (planar b l V x + r • (p.1 • (x • Z))) ≤ r*ε

theorem critical_shear (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (pc : 0 < ‖c‖) (hc : ‖c‖ < 1) (eq : b*l*‖c‖ = 1)
    (group : complexPhaseGroup c = phaseGroup b) {δ : ℝ} (pδ : 0 < δ) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∃ (act : Param → PhaseTorus) (G : Set PhaseTorus),
        Continuous act ∧ (∀ p, act p ∈ phaseGroup b) ∧ MeasurableSet G ∧
        (∀ (P : Measure PhaseTorus) [IsProbabilityMeasure P], FlowInvariant b P → 1-δ ≤ P.real G) ∧
        ∀ V ∈ G, ∃ Z : Plane, d ≤ ‖Z‖ ∧ ‖Z‖ ≤ D ∧ ShearAt b l V Z act (l^m) ε := by
  obtain ⟨C,hC,N,g⟩ := good_mass hb pδ
  obtain ⟨K,pk,A⟩ := approximate hb hl hl' pc hc eq
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pp := zero_lt_one.trans_le hC
  have pt := tau_pos
  refine ⟨τ^2*‖c‖/(4*C),τ^2*C/2,by positivity,by positivity,fun ε pe => ?_⟩
  filter_upwards [scale_selection pc hc pl hl' N pk pe] with m hm
  obtain ⟨n,hn,pn,lo,hi,err⟩ := hm
  obtain ⟨u,hu,en⟩ := direction pc n
  refine ⟨perturb c u n,goodBox C (past n) (weight c u),perturb_cont ..,?_,
    measurable_goodBox ..,g _ _ (by rwa [past_size]) (fun j _ => abs_weight pc hu j) en,?_⟩
  · intro p
    rw [← group]
    exact (complexPhaseOrbit c).range.le_topologicalClosure ⟨_,rfl⟩
  intro V hV
  obtain ⟨a,d⟩ := vector_bounds hC pn pc hu en hV (pow_pos pl m) lo hi
  refine ⟨_,a,d,?_⟩
  intro p hp x hx
  have h₁ := (norm_fst_le p).trans hp
  have hh : ‖(p.1/2) • u‖ ≤ 1 := by
    rw [norm_smul,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) hu
  rw [← shear_eq _ _ _ _ _ _ (pow_pos pl m)]
  exact (A V _ hh n x hx).trans err

end ComplexWeierstrass.Boundary
