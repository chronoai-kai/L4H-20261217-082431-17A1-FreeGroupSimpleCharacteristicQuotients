import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Subgroup.Ker

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      ∀ f : FreeGroup (Fin n) →* S, Function.Surjective f → ¬ f.ker.Characteristic