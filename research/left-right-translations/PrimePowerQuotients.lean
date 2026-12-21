import Target
import NielsenReduction
import Mathlib.GroupTheory.PGroup

/-- If a finite simple quotient has prime-power exponent, its order is that prime.
The abelian characteristic-kernel obstruction therefore applies already at rank two. -/
theorem no_characteristic_simple_quotient_of_prime_power_exponent
    {n : ℕ} (rank : 2 ≤ n) {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (f : FreeGroup (Fin n) →* S) (surjective : Function.Surjective f)
    (p e : ℕ) (prime : p.Prime) (powers : ∀ x : S, x ^ (p ^ e) = 1) :
    ¬ f.ker.Characteristic := by
  let : Fact p.Prime := ⟨prime⟩
  have pGroup : IsPGroup p S :=
    isPGroup_iff_pow_pow_eq_one.mpr (fun x => ⟨e, powers x⟩)
  have cardinal : Nat.card S = p := (pGroup.isSimpleGroup_iff_card_eq).mp inferInstance
  let : IsCyclic S := isCyclic_of_prime_card cardinal
  let : CommGroup S := IsCyclic.commGroup
  exact no_characteristic_abelian_simple_quotient rank f surjective

#print axioms no_characteristic_simple_quotient_of_prime_power_exponent
