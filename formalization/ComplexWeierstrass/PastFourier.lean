import ComplexWeierstrass.LocalFourier

/-! The two-coordinate derivative on a past coset and its Fourier contraction. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Noise
open scoped ENNReal Topology

variable {b l : ℝ}

def vector (b l : ℝ) (V : PhaseTorus) (x : ℝ) (z : group b) : Plane :=
  (deriv (changeInHeight b l V 0 (-1) z) x, deriv (changeInHeight b l V 1 0 z) x)

theorem projection (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (x : ℝ) (a c : ℝ) (z : group b) :
    (frame a c (vector b l V x z)).2 = deriv (changeInHeight b l V a c z) x := by
  obtain ⟨_,h₁⟩ := projected_deriv hb hl hl' V x (a:=0) (c:=-1) (by norm_num)
  obtain ⟨_,h₂⟩ := projected_deriv hb hl hl' V x (a:=1) (c:=0) (by norm_num)
  have he : changeInHeight b l V a c z = fun y =>
      -c * changeInHeight b l V 0 (-1) z y + a * changeInHeight b l V 1 0 z y := by
    funext y
    simp only [changeInHeight,frame]
    ring
  rw [he]
  exact (((((h₁ z).differentiableAt.hasDerivAt).const_mul (-c)).add
    (((h₂ z).differentiableAt.hasDerivAt).const_mul a))).deriv.symm

def fibre (hb : b ≠ 0) (l : ℝ) (V : PhaseTorus) (x : ℝ) (n : ℕ) (u z : group b) :=
  vector b l V x (u + delay hb n z)

theorem spread_fibre (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ)
    (n : ℕ) (u : group b) :
    let q := (b*l)⁻¹
    spread (q^n * (4*Real.pi*q/(1-q))) ((q^n)^2 * ((2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2))
      (law b) (fibre (zero_lt_one.trans hb).ne' l V x n u) := by
  intro q a c h
  simp only [fibre,projection hb hl hl']
  exact projected_covariance hb hl hl' E hp V x h n u

theorem cosine_decay (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ)
    (n : ℕ) (u : group b) (v : Plane) :
    let q := (b*l)⁻¹
    Real.sqrt (Noise.sq v) * (q^n*(4*Real.pi*q/(1-q))) ≤ Real.pi →
    ‖spectrum (law b) (fibre (zero_lt_one.trans hb).ne' l V x n u) v‖^2 ≤
      Real.exp (-(4 * (q^n)^2 * (q^(E.P.natDegree+1))^2)*Noise.sq v) := by
  intro q hv
  refine ((spread_fibre hb hl hl' E hp V x n u).gaussian v hv).trans_eq ?_
  change Real.exp (-(2/Real.pi^2 * ((q^n)^2 *
    ((2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2))) * Noise.sq v) = _
  congr 1
  field_simp
  ring

end ComplexWeierstrass.Past
