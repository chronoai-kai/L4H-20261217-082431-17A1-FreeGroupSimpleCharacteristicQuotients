import Target
import Mathlib

private theorem characteristicKernel_preserves {G S : Type} [Group G] [Group S]
    (f : G →* S) (characteristic : f.ker.Characteristic) (e : G ≃* G) {x : G}
    (killed : f x = 1) : f (e x) = 1 :=
  (Subgroup.characteristic_iff_le_comap.mp characteristic e) killed

theorem characteristic_free_quotient_kills_no_generator {α S : Type} [Group S] [Nontrivial S]
    (f : FreeGroup α →* S) (surj : Function.Surjective f) (h : f.ker.Characteristic) (i : α) :
    f (FreeGroup.of i) ≠ 1 := by
  classical
  intro killed
  have all (j : α) : f (FreeGroup.of j) = 1 := by
    have x := characteristicKernel_preserves f h (FreeGroup.freeGroupCongr (Equiv.swap i j)) killed
    simpa [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of] using x
  have trivial : f = 1 := FreeGroup.ext_hom _ _ (fun a => by simpa using all a)
  obtain ⟨z, hz⟩ := exists_ne (1 : S)
  obtain ⟨w, rfl⟩ := surj z
  rw [trivial] at hz
  exact hz rfl

private def otherGenerators {α : Type} (i : α) : Set (FreeGroup α) :=
  FreeGroup.of '' {j | j ≠ i}

private noncomputable def shear {α : Type} (i : α) (w : FreeGroup α) : FreeGroup α →* FreeGroup α := by
  classical
  exact FreeGroup.lift (fun j => if j = i then FreeGroup.of j * w else FreeGroup.of j)

private theorem shear_fixes_other_words {α : Type} (i : α) (w : FreeGroup α)
    (u : FreeGroup α) (hu : u ∈ Subgroup.closure (otherGenerators i)) : shear i w u = u := by
  classical
  have step : Subgroup.closure (otherGenerators i) ≤
      (shear i w).eqLocus (MonoidHom.id _) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, hj, rfl⟩
    change j ≠ i at hj
    change (shear i w) (FreeGroup.of j) = FreeGroup.of j
    simp [shear, hj]
  exact step hu

private theorem shear_same_generator {α : Type} (i : α) (w : FreeGroup α) :
    shear i w (FreeGroup.of i) = FreeGroup.of i * w := by
  classical
  simp [shear]

private noncomputable def shearEquiv {α : Type} (i : α) (w : FreeGroup α)
    (hw : w ∈ Subgroup.closure (otherGenerators i)) : FreeGroup α ≃* FreeGroup α := by
  classical
  apply MonoidHom.toMulEquiv (shear i w) (shear i w⁻¹)
  · apply FreeGroup.ext_hom _ _
    intro j
    change shear i w⁻¹ (shear i w (FreeGroup.of j)) = FreeGroup.of j
    by_cases same : j = i
    · subst j
      rw [shear_same_generator, map_mul, shear_same_generator,
        shear_fixes_other_words i w⁻¹ w hw]
      group
    · simp [shear, same]
  · apply FreeGroup.ext_hom _ _
    intro j
    change shear i w (shear i w⁻¹ (FreeGroup.of j)) = FreeGroup.of j
    by_cases same : j = i
    · subst j
      rw [shear_same_generator, map_mul, shear_same_generator,
        shear_fixes_other_words i w w⁻¹ ((Subgroup.closure _).inv_mem hw)]
      group
    · simp [shear, same]

theorem no_characteristic_kernel_with_redundant_generator {α S : Type} [Group S] [Nontrivial S]
    (f : FreeGroup α →* S) (surj : Function.Surjective f) (i : α)
    (redundant : f (FreeGroup.of i) ∈ Subgroup.closure
      ((fun a => f (FreeGroup.of a)) '' {j | j ≠ i})) :
    ¬ f.ker.Characteristic := by
  intro characteristic
  have image_eq : (Subgroup.closure (otherGenerators i)).map f =
      Subgroup.closure ((fun a => f (FreeGroup.of a)) '' {j | j ≠ i}) := by
    rw [MonoidHom.map_closure, otherGenerators, Set.image_image]
  have hImage : f (FreeGroup.of i) ∈ (Subgroup.closure (otherGenerators i)).map f :=
    image_eq.symm ▸ redundant
  obtain ⟨w, wOther, wValue⟩ := hImage
  let e := shearEquiv i w⁻¹ ((Subgroup.closure _).inv_mem wOther)
  have killed : f (e (FreeGroup.of i)) = 1 := by
    change f (shear i w⁻¹ (FreeGroup.of i)) = 1
    simp [shear, wValue]
  have back := characteristicKernel_preserves f characteristic e.symm killed
  rw [e.symm_apply_apply] at back
  exact characteristic_free_quotient_kills_no_generator f surj characteristic i back

#print axioms no_characteristic_kernel_with_redundant_generator

theorem no_characteristic_abelian_simple_quotient {n : ℕ} (rank : 2 ≤ n)
    {S : Type} [CommGroup S] [Finite S] [IsSimpleGroup S]
    (f : FreeGroup (Fin n) →* S) (surj : Function.Surjective f) :
    ¬ f.ker.Characteristic := by
  intro h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let _ : Fact (Nat.card S).Prime := ⟨IsSimpleGroup.prime_card⟩
  have bValue : f (FreeGroup.of b) ≠ 1 :=
    characteristic_free_quotient_kills_no_generator f surj h b
  have pow : f (FreeGroup.of a) ∈ Subgroup.zpowers (f (FreeGroup.of b)) :=
    mem_zpowers_of_prime_card rfl bValue
  obtain ⟨k, exponent⟩ := Subgroup.mem_zpowers_iff.mp pow
  have distinct : b ≠ a := by
    intro same
    have values := congrArg Fin.val same
    change 1 = 0 at values
    omega
  apply no_characteristic_kernel_with_redundant_generator f surj a _ h
  rw [← exponent]
  apply (Subgroup.closure _).zpow_mem
  exact Subgroup.subset_closure ⟨b, distinct, rfl⟩

#print axioms no_characteristic_abelian_simple_quotient

theorem characteristic_kernel_preserves_image_order {G S : Type} [Group G] [Group S]
    (f : G →* S) (h : f.ker.Characteristic) (e : G ≃* G) (x : G) :
    orderOf (f (e x)) = orderOf (f x) := by
  have samePow (n : ℕ) : f (e x) ^ n = 1 ↔ f x ^ n = 1 := by
    simp only [← map_pow]
    constructor
    · intro eq
      have back := characteristicKernel_preserves f h e.symm eq
      simpa only [e.symm_apply_apply] using back
    · exact characteristicKernel_preserves f h e
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((samePow _).2 (pow_orderOf_eq_one _))
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((samePow _).1 (pow_orderOf_eq_one _))

theorem characteristic_free_quotient_generators_same_order {α S : Type} [Group S]
    (f : FreeGroup α →* S) (h : f.ker.Characteristic) (i j : α) :
    orderOf (f (FreeGroup.of i)) = orderOf (f (FreeGroup.of j)) := by
  classical
  have eq := characteristic_kernel_preserves_image_order f h
    (FreeGroup.freeGroupCongr (Equiv.swap i j)) (FreeGroup.of i)
  simpa [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of] using eq.symm

#print axioms characteristic_free_quotient_generators_same_order
