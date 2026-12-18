import Mathlib

theorem square_card_le_of_two_commuting_embeddings
    {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    (left right : H →* K) (leftInj : Function.Injective left)
    (rightInj : Function.Injective right) (commutes : ∀ a b : H, Commute (left a) (right b)) :
    (Nat.card H)^2 ≤ Nat.card (Subgroup.center H) * Nat.card K := by
  let product : H × H →* K :=
    { toFun := fun ab => left ab.1 * right ab.2
      map_one' := by simp
      map_mul' := by
        intro a b
        change left (a.1*b.1) * right (a.2*b.2) = (left a.1 * right a.2) * (left b.1 * right b.2)
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (left b.1), (commutes b.1 a.2).eq]
        group }
  have kernel (ab : product.ker) : left ab.val.1 = (right ab.val.2)⁻¹ :=
    eq_inv_of_mul_eq_one_left ab.property
  let project (ab : product.ker) : Subgroup.center H := ⟨ab.val.1, by
    rw [Subgroup.mem_center_iff]
    intro h
    apply leftInj
    rw [map_mul, map_mul, kernel ab]
    exact (commutes h ab.val.2).inv_right.eq⟩
  have projectInj : Function.Injective project := by
    intro a b equal
    have fst : a.val.1 = b.val.1 := congrArg Subtype.val equal
    have snd : a.val.2 = b.val.2 := by
      apply rightInj
      apply inv_injective
      rw [← kernel a, ← kernel b, fst]
    exact Subtype.ext (Prod.ext fst snd)
  have kernelBound := Nat.card_le_card_of_injective project projectInj
  have rangeBound := Nat.card_le_card_of_injective product.range.subtype product.range.subtype_injective
  calc
    (Nat.card H)^2 = Nat.card (H × H) := by rw [Nat.card_prod,pow_two]
    _ = Nat.card ((H × H) ⧸ product.ker) * Nat.card product.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup product.ker
    _ = Nat.card product.ker * Nat.card product.range := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange product).toEquiv, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul kernelBound rangeBound

#print axioms square_card_le_of_two_commuting_embeddings

private theorem lift_inner_automorphisms_to_centralizer {S : Type*} [Group S]
    (H : Subgroup S) (act : H →* MulAut S)
    (conjInj : Function.Injective (MulAut.conj : S →* MulAut S))
    (fixes : ∀ b : H, ∀ h : H, act b h.val = h.val)
    (inner : ∀ b : H, ∃ c : S, MulAut.conj c = act b) :
    ∃ lift : H →* Subgroup.centralizer (H : Set S),
      ∀ b, MulAut.conj (lift b).val = act b := by
  classical
  choose c hc using inner
  have centralizes (b : H) : c b ∈ Subgroup.centralizer (H : Set S) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro h hh
    have same := fixes b ⟨h,hh⟩
    rw [← hc b, MulAut.conj_apply] at same
    calc
      h * c b = (c b * h * (c b)⁻¹) * c b := by rw [same]
      _ = c b * h := by group
  refine ⟨{toFun := fun b => ⟨c b,centralizes b⟩, map_one' := ?_, map_mul' := ?_},hc⟩
  · apply Subtype.ext
    apply conjInj
    change MulAut.conj (c 1) = MulAut.conj 1
    rw [hc, map_one, map_one]
  · intro a b
    apply Subtype.ext
    apply conjInj
    change MulAut.conj (c (a*b)) = MulAut.conj (c a*c b)
    simp only [map_mul, hc]

theorem double_translation_centralizer_bound
    {S : Type*} [Group S] [Finite S] (H : Subgroup S) (a : S)
    (generates : Subgroup.closure ((H : Set S) ∪ {a}) = ⊤)
    (conjInj : Function.Injective (MulAut.conj : S →* MulAut S))
    (left right : H →* MulAut S)
    (leftFix : ∀ b : H, ∀ h : H, left b h.val = h.val)
    (rightFix : ∀ b : H, ∀ h : H, right b h.val = h.val)
    (leftMove : ∀ b : H, left b a = (b : S)⁻¹*a)
    (rightMove : ∀ b : H, right b a = a*(b : S))
    (leftInner : ∀ b : H, ∃ c : S, MulAut.conj c = left b)
    (rightInner : ∀ b : H, ∃ c : S, MulAut.conj c = right b) :
    (Nat.card H)^2 ≤ Nat.card (Subgroup.center H) * Nat.card (Subgroup.centralizer (H : Set S)) := by
  obtain ⟨l,hl⟩ := lift_inner_automorphisms_to_centralizer H left conjInj leftFix leftInner
  obtain ⟨r,hr⟩ := lift_inner_automorphisms_to_centralizer H right conjInj rightFix rightInner
  have lInj : Function.Injective l := by
    intro b c equal
    have acts : left b = left c := (hl b).symm.trans ((congrArg (fun z => MulAut.conj z.val) equal).trans (hl c))
    have values := DFunLike.congr_fun acts a
    rw [leftMove, leftMove] at values
    exact Subtype.ext (inv_injective (mul_right_cancel values))
  have rInj : Function.Injective r := by
    intro b c equal
    have acts : right b = right c := (hr b).symm.trans ((congrArg (fun z => MulAut.conj z.val) equal).trans (hr c))
    have values := DFunLike.congr_fun acts a
    rw [rightMove, rightMove] at values
    exact Subtype.ext (mul_left_cancel values)
  apply square_card_le_of_two_commuting_embeddings l r lInj rInj
  intro b c
  apply Subtype.ext
  apply conjInj
  change MulAut.conj ((l b).val*(r c).val) = MulAut.conj ((r c).val*(l b).val)
  simp only [map_mul, hl, hr]
  apply MulEquiv.toMonoidHom_injective
  apply MonoidHom.eq_of_eqOn_dense generates
  intro x hx
  rcases hx with hh | hx
  · change left b (right c x) = right c (left b x)
    simp only [rightFix c ⟨x,hh⟩, leftFix b ⟨x,hh⟩]
  · have equal : x = a := hx
    subst x
    change left b (right c a) = right c (left b a)
    rw [rightMove, leftMove, map_mul, map_mul, map_inv,
      leftFix b c, rightFix c b, leftMove, rightMove, mul_assoc]

#print axioms double_translation_centralizer_bound
