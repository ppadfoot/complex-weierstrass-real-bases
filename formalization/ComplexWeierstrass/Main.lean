import ComplexWeierstrass.BoundaryGraph

/-! The two main theorems for all real bases. -/
noncomputable section
namespace ComplexWeierstrass

theorem main_results : TheoremA ∧ TheoremB :=
  Response.both_iff_single.mpr Boundary.single

theorem theoremA : TheoremA := main_results.1

theorem theoremB : TheoremB := main_results.2

end ComplexWeierstrass
