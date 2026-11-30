/-
SPDX-License-Identifier: MIT
-/
module

public import Init

@[expose] public section

namespace Mo474161

/-- A permutation of `Fin 5`, given by a function together with its two-sided inverse. -/
structure Perm5 where
  toFun : Fin 5 → Fin 5
  invFun : Fin 5 → Fin 5
  left_inv : ∀ x : Fin 5, invFun (toFun x) = x
  right_inv : ∀ x : Fin 5, toFun (invFun x) = x

/-- The identity permutation on `Fin 5`. -/
def Perm5.id : Perm5 where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of two permutations: `(Perm5.mul p q).toFun x = p.toFun (q.toFun x)`. -/
def Perm5.mul (p q : Perm5) : Perm5 where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun x => q.invFun (p.invFun x)
  left_inv := fun x => by simp [p.left_inv, q.left_inv]
  right_inv := fun x => by simp [p.right_inv, q.right_inv]

/-- Product of a list of permutations. -/
def Perm5.prod : List Perm5 → Perm5
  | [] => Perm5.id
  | g :: gs => Perm5.mul g (Perm5.prod gs)

/-- Number of inversions `(i, j)` with `i < j` and `p.toFun j < p.toFun i`. -/
def Perm5.inversions (p : Perm5) : Nat :=
  ((List.finRange 5).map fun i =>
    ((List.finRange 5).filter fun j => decide (i < j ∧ p.toFun j < p.toFun i)).length).sum

/-- Sign of a permutation: `1` if it has an even number of inversions, `-1` if odd. -/
def Perm5.sign (p : Perm5) : Int :=
  if p.inversions % 2 = 0 then 1 else -1

/-- `b` is a subpermutation of `a` if `b` is a permutation of some sublist of `a`. -/
def Subperm {α : Type} (b a : List α) : Prop :=
  ∃ l : List α, List.Perm b l ∧ List.Sublist l a

/-- Disproof of MathOverflow 474161 (Davenport constant for odd permutations in `S_5`):
the claim that every list of 9 odd permutations in `S_5` has a nonempty subpermutation
whose product is the identity is FALSE. -/
theorem mo_474161_disproof :
    ¬ (∀ a : List Perm5, a.length = 9 →
      (∀ g ∈ a, g.sign = -1) →
      ∃ b : List Perm5, b ≠ [] ∧ Subperm b a ∧ Perm5.prod b = Perm5.id) := by
  sorry

end Mo474161

end
