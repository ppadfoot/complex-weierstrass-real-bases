import Mathlib.Algebra.AlgebraicCard
import ComplexWeierstrass.ResponseJump

/-! Both dimension theorems outside a countable set of pairs, finite in each base. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {a γ δ : ℝ}

theorem distinct_graph (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (hj : Jump b γ) (hd : Jump b δ) (lt : γ < δ) : Sharp b a := by
  apply iterate_step hb hj ha ha'
  intro n hn eq
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : γ < 1 := by linarith [le_mul_of_one_le_left hj.1.le h₁]
  exact graph_fast hb (sub_pos.mpr hg) (sub_lt_self _ hj.1) (jump_fast hb hd (by linarith))

def Verified (b a : ℝ) : Prop :=
  Covered b a ∨ Nonresonant b a ∨ ∃ γ δ, Jump b γ ∧ Jump b δ ∧ γ < δ

theorem Verified.graph (h : Verified b a) (hb : 1 < b) (ha : 0 < a) (ha' : a < 1) :
    Sharp b a := by
  rcases h with h|h|⟨γ,δ,hj,hd,lt⟩
  · exact h.graph hb ha ha'
  · exact nonresonant_graph hb ha ha' h
  · exact distinct_graph hb ha ha' hj hd lt

def exceptional (b : ℝ) := {a : ℝ | 0 < a ∧ a < 1 ∧ ¬ Verified b a}

theorem resonance (h : a ∈ exceptional b) (hj : Jump b γ) :
    ∃ n : ℕ, 0 < n ∧ a+(n:ℝ)*γ = 1 := by
  by_contra! no
  exact h.2.2 (.inr (.inl (.inr ⟨γ,hj,no⟩)))

theorem finite_exceptional (hb : 1 < b) : (exceptional b).Finite := by
  by_cases hi : IsIntegral ℤ b⁻¹
  · obtain ⟨γ,hj⟩ := jump_exists hb hi
    obtain ⟨N,hN⟩ := exists_nat_gt (1/γ)
    refine ((Set.finite_Iio N).image (fun n : ℕ => 1-(n:ℝ)*γ)).subset ?_
    intro a ha
    obtain ⟨n,_,eq⟩ := resonance ha hj
    have hn : (n:ℝ) < N := lt_trans ((lt_div_iff₀ hj.1).mpr (by linarith [ha.1])) hN
    exact ⟨n,show n < N by exact_mod_cast hn,by linarith⟩
  · exact Set.finite_empty.subset fun _ h => (h.2.2 (.inl (.inl hi))).elim

def exceptions := {z : ℝ × ℝ | 1 < z.1 ∧ z.2 ∈ exceptional z.1}

theorem countable_exceptions : exceptions.Countable := by
  let B := {x : ℝ | IsAlgebraic ℤ x} ∩ Ioi 1
  have hb : B.Countable := (Algebraic.countable ℤ ℝ).mono inter_subset_left
  have h : (⋃ b ∈ B, Prod.mk b '' exceptional b).Countable :=
    hb.biUnion fun b h => (finite_exceptional h.2).countable.image _
  refine h.mono ?_
  rintro ⟨b,a⟩ ⟨p,h⟩
  have hi : IsIntegral ℤ b⁻¹ := by
    by_contra hi
    exact h.2.2 (.inl (.inl hi))
  have alg : IsAlgebraic ℤ b := by simpa using hi.isAlgebraic.inv
  exact mem_iUnion₂.mpr ⟨b,⟨alg,p⟩,a,h,rfl⟩

def SingleBoundary : Prop :=
  ∀ b γ : ℝ, 1 < b → IsIntegral ℤ b⁻¹ → Jump b γ → γ < 1 →
    (∀ δ, Jump b δ → δ = γ) → Sharp b (1-γ)

theorem both_iff_single : TheoremA ∧ TheoremB ↔ SingleBoundary := by
  rw [both_iff_boundary]
  refine ⟨fun h b γ hb hi hj hg he => h b γ hb hi hj hg (fun δ hd => (he δ hd).le),?_⟩
  intro h b γ hb hi hj hg hm
  by_cases he : ∀ δ, Jump b δ → δ = γ
  · exact h b γ hb hi hj hg he
  · push Not at he
    obtain ⟨δ,hd,hδ⟩ := he
    exact distinct_graph hb (sub_pos.mpr hg) (sub_lt_self _ hj.1) hd hj ((hm δ hd).lt_of_ne hδ)
theorem theoremA_verified {b a : ℝ} (hb : 1 < b) (ht : Verified b a)
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1) := by
  refine ⟨?_,fun h => smooth_dimensions hb h θ hE hp⟩
  intro ha1 g hg
  rcases ha1.eq_or_lt with rfl|h
  · have H := critical_dimensions hb θ hg hE hp
    norm_num at H ⊢
    exact H
  · exact rough_of_unperturbed_graph hb ha h θ hE hp
      ((ht.graph hb ha h θ).restrict
        (continuous_id.prodMk (continuous_curve hb ha θ)) hE hp) hg

theorem theoremB_verified {b a : ℝ} (hb : 1 < b) (ht : Verified b a)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a) := by
  have h1 : a < 1 := by linarith
  obtain ⟨C,hC,hh⟩ := plus_holder hb ha h1
  have hp : volume (Icc (0:ℝ) 1) ≠ 0 := by simp
  have h := (theoremA_verified hb ht ha 0 (isBounded_Icc _ _) hp).1 h1.le _
    firstWave_lipschitz.neg
  have he : min (3-2*a) (1/a) = 3-2*a :=
    min_eq_left ((le_div_iff₀ ha).mpr (by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1-a by linarith)]))
  rw [he] at h
  exact compact_section ha h1 hC
    ((continuous_curve hb ha 0).sub firstWave_lipschitz.continuous) hh h.2.2.2.smallBalls

end ComplexWeierstrass.Response
