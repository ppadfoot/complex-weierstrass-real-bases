import ComplexWeierstrass.SelectCell

/-! A finite obstruction using a half-measure set of ordinary times.
In particular, no auxiliary sampling law remains to be constructed. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h : ℝ}

def outerMass (b l : ℝ) (V : PhaseTorus) (x r : ℝ) :=
  (imageLaw b l V (Icc (-1) 2)).real (closedBall (planar b l V x) r)

def admissible (b l δ R ε L M a B J m : ℝ) (U : PhaseTorus) (n : ℕ) (x : ℝ) : Prop :=
  let q := (b*l)⁻¹
  let V := phaseShift^[n] U
  L ≤ valueMass b l V x (q^n) ∧
  outerMass b l V x ((7+2*(speed q+1))*q^n) ≤ M ∧
  a ≤ (rectangle b l V x (ε/2) (q^n)).toReal ∧
  (rectangle b l V x (4*R^(-δ)) (4*q^n)).toReal ≤ B ∧
  (rectangle b l V x (2*ε) (2*q^n*R⁻¹)).toReal ≤ J ∧
  7/8 ≤ (law b).real {z : group b |
    m ≤ valueMass b l (phaseShift^[n] (U+z.val)) x (q^n * (R⁻¹/8))}

theorem finite_obstruction (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (ht : 0 < t) (ht' : t < 2) (hh : 0 < h) :
    ∃ δ τ s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ τ < t ∧ t < s ∧
    ∀ᶠ R : ℝ in atTop, ∀ (U : PhaseTorus) (n : ℕ),
      let q := (b*l)⁻¹
      curvature q * b⁻¹^n ≤ R⁻¹/8 →
    ∀ (ε L M a B J m w C : ℝ), 0 < ε → ε ≤ R⁻¹ → ε * speed q ≤ R⁻¹/8 →
      0 < L → 0 < a → 0 < w → 0 < C → 0 ≤ B → 0 ≤ J → 0 < m →
      2 ≤ C*L → M*w ≤ a/4 → C*B ≤ (R^(-δ))^h → C*J ≤ w*R^(-τ) →
    ∀ G : Set ℝ, MeasurableSet G → G ⊆ Icc (0:ℝ) 1 → 1/2 ≤ volume.real G →
      (∀ x ∈ G, admissible b l δ R ε L M a B J m U n x) →
      m ≤ M * R^(-s) := by
  obtain ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,H⟩ := rectangle_gain hb hl hl' E hp ht ht' hh
  refine ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,?_⟩
  filter_upwards [H] with R hR
  intro U n q err ε L M a B J m w C hε hε' round hL ha hw hC hB hJ hm size cost time fine
    G mg sub big good
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  obtain ⟨y,μ,hμ,dom,typ,tube,cap⟩ := select_cell (V:=phaseShift^[n] U) (b:=b) (l:=l)
    (M:=M) (D:=(5+2*(speed q+1))*q^n) (pow_pos hq n) hL hC size mg sub big
    (fun x hx => (good x hx).1) (fun x hx => by
      rw [show (5+2*(speed q+1))*q^n+2*q^n=(7+2*(speed q+1))*q^n by ring]
      exact (good x hx).2.1)
  exact hR U n err ε a w C M B J m y hε hε' round ha hw hC.le hB hJ hm cost time fine
    cap μ dom (typ.mono fun _ hx => sub hx) tube (typ.mono fun x hx => (good x hx).2.2.1)
    (typ.mono fun x hx => (good x hx).2.2.2.1) (typ.mono fun x hx => (good x hx).2.2.2.2.1)
    (typ.mono fun x hx => (good x hx).2.2.2.2.2)

end ComplexWeierstrass.Past
