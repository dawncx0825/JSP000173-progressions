# Three-term progressions and the threshold for longer progressions

Xiru An · [JSP-000173](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0101-0200.md#JSP-000173) · [Erdős problem 179](https://www.erdosproblems.com/179)

[Paper (PDF)](paper/main.pdf) · [Typst source](paper/main.typ) · [Lean theorem](lean/JSP173.lean)

For a positive integer set of size $N$, let $F_3(N,k)$ be the least number of increasing three-term progressions that forces an increasing $k$-term progression. Each progression is counted once by its endpoints. The two conclusions are

$$F_3(N,4)=o(N^2), \qquad \lim_{N\to\infty}\frac{\log F_3(N,k)}{\log N}=2 \quad(k\ge 4).$$

## Verification

The Lean project pins Lean 4.36.0, Mathlib and the partite hypergraph removal library. From the repository root run

```sh
cd lean
lake exe cache get
lake build JSP173
lake env lean JSP173.lean
```

The last command reports

```text
'JSP173.threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP173.erdos179' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first theorem checks the least-threshold characterization. The second combines both asymptotic claims with no additional hypotheses. To typeset the paper, run `typst compile paper/main.typ paper/main.pdf` from the repository root.

## Proof guide

| File | Argument |
| --- | --- |
| [Basic](lean/JSP173/Basic.lean) | The extremal count is attained. Padding a four-term-free set preserves the needed lower bound. |
| [Lower](lean/JSP173/Lower.lean) | A large fiber in a product of three Behrend sets yields a translated middle layer. |
| [Logarithm](lean/JSP173/Logarithm.lean) | The resulting logarithmic bounds give the exponent for every fixed $k\ge 4$. |
| [Structure](lean/JSP173/Structure.lean) | Counting common neighbors and removing points with many exceptional differences yields a large subset with a small difference set. |
| [Removal](lean/JSP173/Removal.lean) | Tuples with a common coordinate sum are recoverable from any face. Filling in one coordinate counts the cost of destroying them. |
| [Packing](lean/JSP173/Packing.lean) | Plünnecke–Ruzsa bounds force a large family of tuples to have the same parameters, contradicting removal. |
| [JSP173](lean/JSP173.lean) | The finite bound implies little-o and the joint theorem. |

## Dependencies and acknowledgements

The exponent question is treated by Jacob Fox and Cosmin Pohoata in [Sets without k-term progressions can have many shorter progressions](https://arxiv.org/abs/1908.09905). Here we give proofs of both assertions and verify them in Lean.

The proof uses the Behrend and Plünnecke–Ruzsa theorems from [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Gabriel Dahia's [partite hypergraph removal theorem](https://github.com/gdahia/HypergraphRemovalLemma/blob/5c86d4a2784fb7905f72b1116f134a85814fd945/HypergraphRemovalLemma/Partite.lean#L272-L280). The latter formalizes the partite result in Terence Tao's [A variant of the hypergraph removal lemma](https://doi.org/10.1016/j.jcta.2005.11.006).

OpenAI Codex assisted with the mathematical arguments, the Lean formalization and the manuscript.
