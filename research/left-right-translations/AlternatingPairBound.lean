import Mathlib

namespace CharacteristicQuotients

/-- Pairwise orthogonal nondegenerate pairs in the perpendicular of a vector
with nonzero associated functional leave room for two more dimensions. -/
theorem alternating_pair_bound {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {m : ℕ}
    (B : LinearMap.BilinForm K E) (alternating : B.IsAlt) (r : E)
    (functional_ne : B r ≠ 0) (w : Fin m × Bool → E)
    (perpendicular : ∀ p, B r (w p) = 0)
    (cross : ∀ p q, p.1 ≠ q.1 → B (w p) (w q) = 0)
    (paired : ∀ i, B (w (i, false)) (w (i, true)) ≠ 0) :
    2 * m + 2 ≤ Module.finrank K E := by
  classical
  let W : Option (Fin m × Bool) → E := fun p => p.elim r w
  have opposite_ne (p : Fin m × Bool) : B (w p) (w (p.1, !p.2)) ≠ 0 := by
    obtain ⟨i, b⟩ := p
    cases b
    · exact paired i
    · intro h
      exact paired i (neg_eq_zero.mp ((alternating.neg_eq _ _).trans h))
  have independent : LinearIndependent K W := by
    rw [Fintype.linearIndependent_iff]
    intro c total
    have some_zero (p : Fin m × Bool) : c (some p) = 0 := by
      let q : Fin m × Bool := (p.1, !p.2)
      have evaluated := congrArg (B.flip (w q)) total
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at evaluated
      change (∑ k, c k * B (W k) (w q)) = 0 at evaluated
      have other (k : Option (Fin m × Bool)) (_ : k ∈ Finset.univ) (hne : k ≠ some p) :
          c k * B (W k) (w q) = 0 := by
        cases k with
        | none => simp [W, perpendicular]
        | some t =>
          have ht : t ≠ p := fun h => hne (congrArg some h)
          change c (some t) * B (w t) (w q) = 0
          by_cases hi : t.1 = p.1
          · have hb : t.2 ≠ p.2 := fun h => ht (Prod.ext hi h)
            have opposite : t.2 = !p.2 := by
              cases hp : p.2 <;> cases hval : t.2 <;> simp_all
            have same : t = q := Prod.ext hi opposite
            rw [same, alternating (w q), mul_zero]
          · rw [cross t q hi, mul_zero]
      rw [Finset.sum_eq_single (some p) other (by simp)] at evaluated
      exact (mul_eq_zero.mp evaluated).resolve_right (opposite_ne p)
    have sum_zero : (∑ p, c (some p) • W (some p)) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [some_zero, zero_smul]
    have first_zero : c none • r = 0 := by
      rw [Fintype.sum_option, sum_zero, add_zero] at total
      exact total
    have r_ne : r ≠ 0 := by
      intro hr
      exact functional_ne (by simp [hr])
    intro p
    cases p with
    | none => exact (smul_eq_zero.mp first_zero).resolve_right r_ne
    | some p => exact some_zero p
  let U := (B r).ker
  let inKer (p : Option (Fin m × Bool)) : U :=
    ⟨W p, by
      change B r (W p) = 0
      cases p with
      | none => exact alternating r
      | some p => exact perpendicular p⟩
  have independent_in_ker : LinearIndependent K inKer := by
    rw [Fintype.linearIndependent_iff]
    intro c total
    apply Fintype.linearIndependent_iff.mp independent c
    simpa using congrArg U.subtype total
  have count := independent_in_ker.fintype_card_le_finrank
  have codimension := Module.Dual.finrank_ker_add_one_of_ne_zero functional_ne
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at count
  change m * 2 + 1 ≤ Module.finrank K ((B r).ker) at count
  omega

private def evaluationForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    LinearMap.BilinForm K (V × Module.Dual K V) where
  toFun p :=
    { toFun := fun q => p.2 q.1 - q.2 p.1
      map_add' := by
        intro x y
        simp
        ring
      map_smul' := by
        intro a x
        simp
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (x.2 + y.2) z.1 - z.2 (x.1 + y.1) =
      x.2 z.1 - z.2 x.1 + (y.2 z.1 - z.2 y.1)
    simp
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change (a • x.2) z.1 - z.2 (a • x.1) = a * (x.2 z.1 - z.2 x.1)
    simp
    ring

/-- A common vector and functional detecting the commutators give one fewer
commuting pair than the dimension of the underlying representation. -/
theorem endomorphism_pair_bound {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {m : ℕ}
    (A : Fin m × Bool → Module.End K V) (v : V) (f : Module.Dual K V) (hf : f ≠ 0)
    (cross : ∀ p q, p.1 ≠ q.1 → Commute (A p) (A q))
    (detect : ∀ i, f (A (i, false) (A (i, true) v)) ≠ f (A (i, true) (A (i, false) v))) :
    m + 1 ≤ Module.finrank K V := by
  let B : LinearMap.BilinForm K (V × Module.Dual K V) := evaluationForm
  let w (p : Fin m × Bool) : V × Module.Dual K V := (A p v, f.comp (A p))
  have alt : B.IsAlt := fun x => sub_self (x.2 x.1)
  have functional_ne : B (v, f) ≠ 0 := by
    intro h
    apply hf
    ext z
    have at_z := LinearMap.congr_fun h (z, 0)
    change f z - (0 : Module.Dual K V) v = (0 : Module.Dual K V) z at at_z
    simpa using at_z
  have perpendicular (p : Fin m × Bool) : B (v, f) (w p) = 0 :=
    sub_self (f (A p v))
  have orthogonal (p q : Fin m × Bool) (h : p.1 ≠ q.1) : B (w p) (w q) = 0 := by
    have eq := congrArg (fun M : Module.End K V => f (M v)) (cross p q h).eq
    exact sub_eq_zero.mpr eq
  have paired (i : Fin m) : B (w (i, false)) (w (i, true)) ≠ 0 :=
    sub_ne_zero.mpr (detect i)
  have count := alternating_pair_bound B alt (v, f) functional_ne w perpendicular orthogonal paired
  rw [Module.finrank_prod, Subspace.dual_finrank_eq] at count
  omega

end CharacteristicQuotients

#print axioms CharacteristicQuotients.alternating_pair_bound

#print axioms CharacteristicQuotients.endomorphism_pair_bound
