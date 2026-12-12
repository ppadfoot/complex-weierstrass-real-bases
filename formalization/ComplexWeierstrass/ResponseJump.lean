import ComplexWeierstrass.ResponseDescent

/-! Iteration of the transverse derivative step and reduction to a single boundary at each base. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {a γ : ℝ}

def Jump (b γ : ℝ) : Prop :=
  0 < γ ∧ ∃ c : ℂ, ‖c‖ = b^(-γ) ∧ complexPhaseGroup c = phaseGroup b

theorem jump_exists (hb : 1 < b) (hi : IsIntegral ℤ b⁻¹) : ∃ γ, Jump b γ := by
  obtain ⟨c,pc,hc,h⟩ := exists_transverse hb hi
  refine ⟨-Real.log ‖c‖/Real.log b,div_pos (neg_pos.mpr (Real.log_neg pc hc))
    (Real.log_pos hb),c,?_,h⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hb),← neg_div,neg_neg,
    mul_div_cancel₀ _ (Real.log_pos hb).ne',Real.exp_log pc]

theorem jump_fast (hb : 1 < b) (H : Jump b γ) (h : 1 < a+γ) : Fast b (b^(-a)) := by
  obtain ⟨_,c,hc,eq⟩ := H
  have pb := zero_lt_one.trans hb
  refine ⟨c,hc.symm ▸ Real.rpow_pos_of_pos pb _,?_,eq⟩
  rw [hc,mul_assoc,← Real.rpow_add pb]
  have lt := Real.rpow_lt_rpow_of_exponent_lt hb (show -a + -γ < -1 by linarith)
  rw [Real.rpow_neg_one] at lt
  exact (mul_lt_mul_of_pos_left lt pb).trans_eq (mul_inv_cancel₀ pb.ne')

theorem jump_step (hb : 1 < b) (H : Jump b γ) (ha : 0 < a) (h : a+γ < 1)
    (test : Sharp b (a+γ)) : Sharp b a := by
  obtain ⟨p,c,hc,eq⟩ := H
  exact graph_step hb ha (by linarith : a < a+γ) h
    (by rw [hc,← Real.rpow_add (zero_lt_one.trans hb),neg_add] : b^(-a)*‖c‖ = b^(-(a+γ)))
    eq test

theorem iterate_step (hb : 1 < b) (H : Jump b γ) (ha : 0 < a) (ha' : a < 1)
    (boundary : ∀ n : ℕ, 0 < n → a+(n:ℝ)*γ = 1 → Sharp b (1-γ)) : Sharp b a := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((1-a)/γ)
  have last : 1 < a+(N:ℝ)*γ := by linarith [(div_lt_iff₀ H.1).mp hN]
  clear hN
  induction N generalizing a with
  | zero => simp at last; linarith
  | succ N ih =>
    rcases lt_trichotomy (a+γ) 1 with h|h|h
    · apply jump_step hb H ha h
      apply ih (add_pos ha H.1) h
      · intro n hn eq
        apply boundary (n+1) (by omega)
        push_cast
        linarith
      · push_cast at last
        linarith
    · have eq := boundary 1 (by decide) (by simpa using h)
      rwa [show 1-γ = a by linarith] at eq
    · exact graph_fast hb ha ha' (jump_fast hb H h)

def Nonresonant (b a : ℝ) : Prop :=
  ¬ IsIntegral ℤ b⁻¹ ∨ ∃ γ, Jump b γ ∧ ∀ n : ℕ, 0 < n → a+(n:ℝ)*γ ≠ 1

theorem nonresonant_graph (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (H : Nonresonant b a) : Sharp b a := by
  rcases H with hi|⟨γ,hj,skip⟩
  · exact graph_of_inverse hb hi ha ha'
  · exact iterate_step hb hj ha ha' (fun n pn eq => (skip n pn eq).elim)

def BoundaryInput : Prop :=
  ∀ b γ : ℝ, 1 < b → IsIntegral ℤ b⁻¹ → Jump b γ → γ < 1 →
    (∀ δ, Jump b δ → δ ≤ γ) → Sharp b (1-γ)

theorem both_iff_boundary : TheoremA ∧ TheoremB ↔ BoundaryInput := by
  rw [both_iff_reciprocal]
  constructor
  · exact fun h b γ hb hi hj hg _ => h b _ hb hi (sub_pos.mpr hg) (sub_lt_self _ hj.1)
  intro h b a hb hi ha ha'
  obtain ⟨γ,hj⟩ := jump_exists hb hi
  apply iterate_step hb hj ha ha'
  intro n hn eq
  have hg : γ < 1 := by
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [le_mul_of_one_le_left hj.1.le h₁]
  by_cases hm : ∀ δ, Jump b δ → δ ≤ γ
  · exact h b γ hb hi hj hg hm
  · push Not at hm
    obtain ⟨δ,hd,hδ⟩ := hm
    exact graph_fast hb (sub_pos.mpr hg) (sub_lt_self _ hj.1)
      (jump_fast hb hd (by linarith))

end ComplexWeierstrass.Response
