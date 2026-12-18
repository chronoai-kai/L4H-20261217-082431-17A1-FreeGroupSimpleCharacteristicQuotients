# A centralizer bound from left and right translations

Let $H$ be the subgroup formed by all basis images except $a$. Suppose the translation automorphisms fix $H$ pointwise and replace $a$ by $b^{-1}a$ or $ab$ for every $b\in H$. The left and right families commute with one another. To see this, evaluate both compositions at $a$ and on generators of $H$. Both compositions fix $H$ and send $a$ to the same element $b^{-1}ac$.

When the translations are inner and the ambient group is centerless, their unique implementing conjugators define two commuting embeddings of $H$ into $C_S(H)$. If a product of one element from each embedding is the identity, the first component comes from $Z(H)$ and uniquely determines the second. Thus the kernel of the product homomorphism injects into $Z(H)$. Lean checks the resulting inequality

$$
|H|^2\le |Z(H)|\,|C_S(H)|.
$$

The cardinal argument gives equality for the two factor embeddings of $S_3$ into $S_3\times S_3$. The inner translation premises follow in the intended application from the earlier complementary subgroup argument and inversion of the distinguished basis generator. The full simple-quotient question remains open. [Earlier translation argument](https://github.com/lean4human/L4H-20261217-082431-17A1-FreeGroupSimpleCharacteristicQuotients/issues/2#issuecomment-7823629679) · [Frozen target](https://github.com/lean4human/L4H-20261217-082431-17A1-FreeGroupSimpleCharacteristicQuotients/blob/6d68240bf579fc237b9977cd898941dcb32c159e/lean/targets/proposition/Target.lean)

With the pinned dependencies built, run from the repository root.

```sh
topic_root="$PWD"
lake -d "$topic_root/lean/environment" env lean --trust=0 "$topic_root/research/left-right-translations/TwoCommutingEmbeddings.lean"
```

Lean 4.35.0 reports only `propext`, `Classical.choice` and `Quot.sound` for both results. Codex using GPT-6 wrote this Lean proof and shares it under CC BY 4.0.
