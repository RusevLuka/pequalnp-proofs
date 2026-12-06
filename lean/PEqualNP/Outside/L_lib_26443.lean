import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26443 : (
  let N : List (List ℕ) := [[2, 6, 7], [2, 4], [3, 6, 10], [4, 7], [5, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1], [4, 7]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  have hp : ∀ a : Fin 4, [0, 7, 8, 9].getD ((a.1 + 1) % 4) 0 ∈ N.getD ([0, 7, 8, 9].getD a.1 0) [] := by decide
  have hq : ∀ b : Fin 3, [1, 2, 6].getD ((b.1 + 1) % 3) 1 ∈ N.getD ([1, 2, 6].getD b.1 1) [] := by decide
  have hne : ∀ (a : Fin 4) (b : Fin 3), [0, 7, 8, 9].getD a.1 0 ≠ [1, 2, 6].getD b.1 1 := by decide
  refine ⟨fun i => [0, 7, 8, 9].getD (i % 4) 0, fun i => [1, 2, 6].getD (i % 3) 1, rfl, rfl, ?_, ?_⟩
  · intro i
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have h3 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    dsimp only
    rw [h4, h3]
    exact ⟨hp ⟨i % 4, Nat.mod_lt i (by decide)⟩, hq ⟨i % 3, Nat.mod_lt i (by decide)⟩⟩
  · intro i j
    exact hne ⟨i % 4, Nat.mod_lt i (by decide)⟩ ⟨j % 3, Nat.mod_lt j (by decide)⟩
