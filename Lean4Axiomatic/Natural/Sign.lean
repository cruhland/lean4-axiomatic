module
public import Lean4Axiomatic.Natural.Addition
public import Lean4Axiomatic.Sign

@[expose] public section

/-!
# Natural number signedness

There are no negative natural numbers, so this file covers positive numbers and
zero.
-/

namespace Lean4Axiomatic.Natural

open Signed (Positive)

/-!
## Axioms
-/

/--
Definition of positive natural numbers.

All other properties of positive natural numbers can be derived from this.
-/
class Sign (ℕ : Type) [Core ℕ] where
  /-- Definition, properties, and syntax for the `Positive` predicate. -/
  positivity : Signed.Positivity ℕ

attribute [implicit_reducible, instance] Sign.positivity

/-!
## Derived properties

These results follow from the generic definitions in `Sign` and don't depend on
a specific implementation of natural numbers.
-/

variable {ℕ : Type} [Core ℕ] [Sign ℕ]

/--
The `Positive` predicate respects equivalence.

**Property intuition**: This must be true for `Positive` to make sense as a
predicate.

**Proof intuition**: From the definition of `Positive`, this is equivalent to
proving `n₁ ≄ 0 → n₂ ≄ 0`. Use substitution on `· ≄ ·` to complete the proof.
-/
@[gcongr]
theorem positive_subst {n₁ n₂ : ℕ} : n₁ ≃ n₂ → Positive n₁ → Positive n₂ := by
  intro (_ : n₁ ≃ n₂) (_ : Positive n₁)
  show Positive n₂
  have : n₁ ≄ 0 := Signed.positive_defn.mp ‹Positive n₁›
  have : n₂ ≄ 0 := by prw [‹n₁ ≃ n₂›] ‹n₁ ≄ 0›
  have : Positive n₂ := Signed.positive_defn.mpr ‹n₂ ≄ 0›
  exact this

instance positive_substitutive
    : AA.Substitutive₁ (α := ℕ) Positive (· ≃ ·) (· → ·)
    := {
  subst₁ := positive_subst
}

/--
The successor of any natural number is positive.

**Intuition**: By the axioms, successors are not zero, and positive numbers are
exactly the nonzero numbers.
-/
theorem step_positive {n : ℕ} : Positive (step n) :=
  Signed.positive_defn.mpr step_neqv_zero

-- TODO: move/remove each definition until Positive is gone

end Lean4Axiomatic.Natural
