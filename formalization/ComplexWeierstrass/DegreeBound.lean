import ComplexWeierstrass.FastConjugate

/-! A sufficient condition in terms of the degree. This includes every real quadratic base. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

open Polynomial

private theorem product_bound (d : ℝ) (S : Multiset ℂ) (h : ∀ z ∈ S, 1 ≤ d*‖z‖) :
    1 ≤ d^S.card * ‖S.prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.card_cons,pow_succ,Multiset.prod_cons,norm_mul]
    exact (one_le_mul_of_one_le_of_one_le (h z (Multiset.mem_cons_self ..))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))).trans_eq (by ring)

/-- The product formula applied after multiplying each remaining modulus
by the slope growth factor. Adapted from PrimitiveEquation.contracting_root. -/
theorem fast_of_degree (hb : 1 < b) (E : PrimitiveEquation b) (hp : E.p = 1)
    (test : (b*l)^(E.P.natDegree-1) < b) : Fast b l := by
  have pb := zero_lt_one.trans hb
  let R := E.P.map (algebraMap ℤ ℂ)
  have emf : Function.Injective (algebraMap ℤ ℂ) := FaithfulSMul.algebraMap_injective _ _
  have R0 : R ≠ 0 := fun h => E.primitive.ne_zero
    ((map_injective _ emf).eq_iff.mp (h.trans (Polynomial.map_zero _).symm))
  have rb : (b:ℂ) ∈ R.roots := (mem_roots R0).mpr
    (by simpa only [R,IsRoot,eval_map_algebraMap] using E.complex_root)
  obtain ⟨S,hs⟩ := Multiset.exists_cons_of_mem rb
  have cc : R.coeff 0 = 1 := by dsimp only [R];rw [coeff_map,← E.constant,hp];simp
  have lc : R.leadingCoeff = (E.P.leadingCoeff:ℂ) := leadingCoeff_map_of_injective emf _
  have na : E.P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr E.primitive.ne_zero
  have ao : 1 ≤ ‖R.leadingCoeff‖ := by
    rw [lc,Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |E.P.leadingCoeff| by have h := abs_pos.mpr na;omega)
  have pc := congrArg (fun z : ℂ => ‖z‖)
    ((IsAlgClosed.splits R).coeff_zero_eq_leadingCoeff_mul_prod_roots)
  simp only [cc,hs,Multiset.prod_cons,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pb] at pc
  have card : E.P.natDegree = S.card+1 := by
    rw [← natDegree_map_eq_of_injective emf,(IsAlgClosed.splits R).natDegree_eq_card_roots,
      hs,Multiset.card_cons]
  rw [card,Nat.add_sub_cancel] at test
  have om : ∃ c ∈ S, b*l*‖c‖ < 1 := by
    by_contra! bad
    have low := product_bound _ S bad
    have high : b*‖S.prod‖ ≤ 1 :=
      (le_mul_of_one_le_left (mul_nonneg pb.le (norm_nonneg _)) ao).trans_eq pc.symm
    have pos : 0 < ‖S.prod‖ := (norm_nonneg _).lt_of_ne (by
      intro h;rw [← h,mul_zero] at low;norm_num at low)
    exact (mul_lt_mul_of_pos_right test pos).not_ge (high.trans low)
  obtain ⟨c,cm,c1⟩ := om
  have belongs : c ∈ R.roots := by rw [hs];exact Multiset.mem_cons_of_mem cm
  have rtc := isRoot_of_mem_roots belongs
  have cn : c ≠ 0 := by
    intro z;subst c
    have hzero := coeff_zero_eq_zero_of_zero_isRoot rtc
    rw [cc] at hzero
    exact one_ne_zero hzero
  exact ⟨c,norm_pos_iff.mpr cn,c1,transverse E
    (by simpa only [R,IsRoot,eval_map_algebraMap] using rtc)⟩

def LowDegree (b a : ℝ) :=
  ∃ Q : ℤ[X], Q ≠ 0 ∧ aeval b Q = 0 ∧ (1-a)*(↑(Q.natDegree-1) : ℝ) < 1

def Quadratic (b : ℝ) :=
  ∃ Q : ℤ[X], Q ≠ 0 ∧ aeval b Q = 0 ∧ Q.natDegree ≤ 2

theorem Quadratic.low {a : ℝ} (h : Quadratic b) (ha : 0 < a) (ha' : a < 1) :
    LowDegree b a := by
  obtain ⟨Q,hQ,hb,hd⟩ := h
  have hm : (↑(Q.natDegree-1) : ℝ) ≤ 1 := by exact_mod_cast (by omega : Q.natDegree-1 ≤ 1)
  exact ⟨Q,hQ,hb,(mul_le_of_le_one_right (by linarith : 0 ≤ 1-a) hm).trans_lt (by linarith)⟩

theorem fast_of_low {a : ℝ} (hb : 1 < b) (hi : IsIntegral ℤ b⁻¹)
    (ha : a < 1) (low : LowDegree b a) : Fast b (b^(-a)) := by
  obtain ⟨Q,hQ,h,hd⟩ := low
  obtain ⟨E⟩ := primitiveEquation_nonempty (zero_lt_one.trans hb).ne' ⟨Q,hQ,h⟩
  have hp := (one_iff hb E).mpr hi
  have hm := natDegree_le_of_dvd ((E.annihilator Q).mp h) hQ
  have hh : (↑(E.P.natDegree-1):ℝ) ≤ (↑(Q.natDegree-1):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hm 1
  apply fast_of_degree hb E hp
  have h₀ := zero_lt_one.trans hb
  have eq : b*b^(-a) = b^(1-a) := by rw [sub_eq_add_neg,Real.rpow_add h₀,Real.rpow_one]
  rw [eq,← Real.rpow_mul_natCast h₀.le]
  exact (Real.rpow_lt_rpow_of_exponent_lt hb
    ((mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha.le)).trans_lt hd)).trans_eq (Real.rpow_one _)

end ComplexWeierstrass.Conjugate
