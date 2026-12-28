# Lean formalization of *A proof of the Bollobás–Eldridge–Catlin conjecture*

**Paper authors** · Dong-yeap Kang and Jaehoon Kim

The main theorem proves the Bollobás–Eldridge–Catlin conjecture **for all sufficiently large $n$**. This repository contains Lean 4 statements and proofs of all 23 numbered results in the paper, including the stability theorem and the sharp degree threshold for approximate packing.

[Lean entry point](Papers/Paper01/Main.lean) · [Combined proof](Papers/Paper01/FinalResults.lean#L21-L22) · [Theorem index](#theorem-index) · [Build and check](#build-and-check)

## Abstract

Bollobás and Eldridge (1978) and, independently, Catlin (1976) conjectured that two graphs $H$ and $F$ on $n$ vertices *pack*, that is, have edge-disjoint copies on the same set of $n$ vertices, whenever

```math
(\Delta(H)+1)(\Delta(F)+1)\le n+1.
```

This bound would be best possible, since disjoint unions of cliques give counterexamples of arbitrarily large order if $n+1$ is replaced by $n+2$. We prove the conjecture for all sufficiently large $n$.

Along the way, we prove the following stability result. Suppose that $\Delta(H)\Delta(F)\le n$ and that $H$ and $F$ do not pack. Then, as $\min\lbrace \Delta(H),\Delta(F)\rbrace\to\infty$, we have $\Delta(H)\Delta(F)=(1-o(1))n$. Moreover, all but $o(n)$ vertices of one of the two graphs, say $H$, have a neighborhood spanning $(1-o(1))\Delta(H)^2/2$ edges, and at least one vertex of $F$ has a neighborhood spanning $(1-o(1))\Delta(F)^2/2$ edges.

We also answer a question of Kim and Liu. They proved that for every $0<\varepsilon<1$ there is an integer $d_0$ such that, for every $n$, two graphs $H$ and $F$ on $n$ vertices pack whenever $\Delta(H),\Delta(F)\ge d_0$ and $\Delta(H)\Delta(F)\le(1-\varepsilon)n$, and they asked whether one can take $d_0=O(1/\varepsilon)$. We determine the least such $d_0$ for all sufficiently small $\varepsilon$ and show that it is $2/\varepsilon+O(1)$ as $\varepsilon\to0$.

## Main results in Lean

In Lean, a [packing](Papers/Shared/GraphTheory/Packing.lean#L30-L34) is a bijection between the vertex sets that sends each edge of the first graph to a nonedge of the second. The following declaration in `Papers.Paper01` combines the three main results.

```lean
theorem all_main_results : Theorem11 ∧ Theorem12 ∧ Corollary13 :=
  ⟨theorem11, theorem12, corollary13⟩
```

[Statements.lean](Papers/Paper01/Statements.lean) defines the three propositions. [CheckPaper01.lean](Scripts/CheckPaper01.lean#L13-L59) checks the proofs against the expanded statements.

### Theorem 1.1 · Packing for large graphs

A single order threshold works for all pairs of graphs. The [proof by cases](Papers/Paper01/Theorem11.lean#L11-L24) combines the [large-degree case](Papers/Paper01/InternalResults.lean#L19-L20) with a [Lean proof of Kim and Liu’s bounded-degree theorem](Papers/Paper01/KimLiuProof.lean#L16-L17).

The [clique construction](Papers/Paper01/CliqueExample.lean#L98-L100) attains $n+2$ and gives [nonpacking pairs of arbitrarily large order](Papers/Paper01/CliqueExample.lean#L143-L153). [Adding one isolated vertex to each graph](Papers/Paper01/CliqueExample.lean#L156-L186) restores the bound and yields a packing.

### Theorem 1.2 · Stability

The [formal statement](Papers/Paper01/Statements.lean#L23-L38) gives three sufficient conditions for packing with a common degree threshold. Their contrapositives give the stability conclusion in the abstract. Write $d$ for the smaller maximum degree and put $\delta=d^{-1/100000}$. For sufficiently large $d$, if the graphs do not pack and $\Delta(H)\Delta(F)\le n$, then their degree product exceeds $(1-\delta)n$.

In one graph, more than $(1-\delta)n$ vertices have a neighborhood spanning more than $(1-\delta)\Delta^2/2$ edges. In the other graph, at least one vertex has this property. Here $\Delta$ denotes the maximum degree of the graph in question. The [Lean definitions](Papers/Paper01/Definitions.lean#L25-L41) count each edge in a neighborhood twice.

### Corollary 1.3 · The question of Kim and Liu

The [threshold](Papers/Paper01/Definitions.lean#L49-L67) must work for **every** $n$. For all sufficiently small $\varepsilon>0$, the [corollary](Papers/Paper01/Statements.lean#L40-L50) gives the exact value

```math
d_0(\varepsilon)
= \left\lfloor
  \frac{1}{1-\sqrt{\frac{1-2\varepsilon}{1-\varepsilon}}}
  \right\rfloor+1.
```

The proof also gives bounds for all $0<\varepsilon\le 1/2$ and shows that $d_0(\varepsilon)=0$ for $1/2<\varepsilon<1$.

## Theorem index

The numbering follows the paper. The **Statement** column links to a proposition and the **Proof** column links to its proof in `Papers.Paper01`.

| Result | Subject | Statement | Proof |
| --- | --- | --- | --- |
| Theorem 1.1 | Packing at sufficiently large order | [`Theorem11`](Papers/Paper01/Statements.lean#L20) | [`theorem11`](Papers/Paper01/FinalResults.lean#L17) |
| Theorem 1.2 | Stability | [`Theorem12`](Papers/Paper01/Statements.lean#L37) | [`theorem12`](Papers/Paper01/StabilityProof.lean#L20) |
| Corollary 1.3 | Degree thresholds | [`Corollary13`](Papers/Paper01/Statements.lean#L45) | [`corollary13`](Papers/Paper01/InternalResults.lean#L24) |
| Lemma 3.1 | Obstruction to packing | [`Lemma31`](Papers/Paper01/Obstruction.lean#L33) | [`lemma31`](Papers/Paper01/StabilityProof.lean#L16) |
| Proposition 3.2 | Two small average deficits | [`Proposition32`](Papers/Paper01/StructuralStatements.lean#L21) | [`proposition32`](Papers/Paper01/BothProof.lean#L20) |
| Proposition 3.3 | One large average deficit | [`Proposition33`](Papers/Paper01/StructuralStatements.lean#L33) | [`proposition33`](Papers/Paper01/ManyProof.lean#L20) |
| Lemma 4.1 | Packing with constraints | [`Lemma41`](Papers/Paper01/GraphLemmaStatements.lean#L71) | [`lemma41`](Papers/Paper01/GraphPackingProof.lean#L17) |
| Lemma 4.2 | Simultaneous placement | [`Lemma42`](Papers/Paper01/ArrayPlacement.lean#L25) | [`lemma42`](Papers/Paper01/RetainProof.lean#L38) |
| Lemma 4.3 | Lopsided local lemma | [`Lemma43`](Papers/Paper01/LocalLemma.lean#L15) | [`lemma43`](Papers/Paper01/LocalLemma.lean#L26) |
| Lemma 4.4 | Switching constrained bijections | [`Lemma44`](Papers/Paper01/SwapLemma.lean#L15) | [`lemma44`](Papers/Paper01/SwapLemma.lean#L26) |
| Lemma 4.5 | Conditional moments of permutations | [`Lemma45`](Papers/Paper01/PermutationMoments.lean#L15) | [`lemma45`](Papers/Paper01/PermutationMoments.lean#L26) |
| Lemma 5.1 | Retention of lines and rectangles | [`Lemma51`](Papers/Paper01/Retention.lean#L28) | [`lemma51`](Papers/Paper01/RetainProof.lean#L17) |
| Lemma 5.2 | Simultaneous hits and avoidance | [`Lemma52`](Papers/Paper01/HitLemma.lean#L53) | [`lemma52`](Papers/Paper01/HitLemma.lean#L56) |
| Lemma 5.3 | One-round tail bound | [`Lemma53`](Papers/Paper01/RoundTail.lean#L20) | [`lemma53`](Papers/Paper01/RoundTail.lean#L29) |
| Lemma 6.1 | Decomposition into dense parts | [`Lemma61`](Papers/Paper01/PartsProof.lean#L18) | [`lemma61`](Papers/Paper01/PartsProof.lean#L25) |
| Lemma 6.2 | Completing the packing | [`Lemma62`](Papers/Paper01/TableStatements.lean#L27) | [`lemma62`](Papers/Paper01/TableProof.lean#L28) |
| Lemma 6.3 | Units and representative graphs | [`Lemma63`](Papers/Paper01/UnitsProof.lean#L17) | [`lemma63`](Papers/Paper01/UnitsProof.lean#L23) |
| Lemma 6.4 | Color palettes | [`Lemma64`](Papers/Paper01/PaletteStatements.lean#L23) | [`lemma64`](Papers/Paper01/PaletteProof.lean#L19) |
| Lemma 7.1 | Rounding with fixed margins | [`Lemma71`](Papers/Paper01/RoundingProof.lean#L18) | [`lemma71`](Papers/Paper01/RoundingProof.lean#L31) |
| Lemma 8.1 | Column placement | [`Lemma81`](Papers/Paper01/ColumnProof.lean#L34) | [`lemma81`](Papers/Paper01/ColumnProof.lean#L37) |
| Lemma 10.1 | A single draw | [`Lemma101`](Papers/Paper01/SingleDrawProof.lean#L18) | [`lemma101`](Papers/Paper01/SingleDrawProof.lean#L34) |
| Lemma 10.2 | Equal inclusion probabilities | [`Lemma102`](Papers/Paper01/EqualDrawProof.lean#L20) | [`lemma102`](Papers/Paper01/EqualDrawProof.lean#L30) |
| Lemma 10.3 | Hall condition with a reserve | [`Lemma103`](Papers/Paper01/ReserveProof.lean#L14) | [`lemma103`](Papers/Paper01/ReserveProof.lean#L22) |

## Build and check

The project uses [Lean 4.36.0](lean-toolchain) and the [Mathlib revision specified in the Lake configuration](lakefile.toml). The [Lake manifest](lake-manifest.json) pins the dependencies.

### Check the main results

With Git and Elan installed, run the following from the repository root in a Linux or WSL terminal.

```bash
lake exe cache get
lake build
lake env lean Scripts/CheckPaper01.lean
```

The [check file](Scripts/CheckPaper01.lean#L77-L97) prints the main statements and lists the axioms used by their proofs, including the combined proof `all_main_results`.

### Full axiom audit

With Python 3.10 or later, run the [verification script](Scripts/verify.py) to build the library, check the expanded statements and audit [3,413 named proofs](Scripts/Audit.lean).

```bash
python3 -B Scripts/verify.py
```

The audit checks that each declaration appears exactly once in the output and that its proof depends only on axioms from the list `propext`, `Classical.choice` and `Quot.sound`.

## License and acknowledgements

The Lean formalization was developed with substantial assistance from OpenAI Codex.

We thank the contributors to the following projects. The module links point to the original notices and descriptions of the changes made here.

| Module | Source and credit | License |
| --- | --- | --- |
| [Graph packing](Papers/Shared/GraphTheory/Packing.lean#L1-L19) | Formal Conjectures · Copyright 2026 The Formal Conjectures Authors. | [Apache 2.0](Papers/Shared/GraphTheory/LICENSE-Apache-2.0.txt) |
| [Sauer–Spencer](Papers/Shared/GraphTheory/SauerSpencer.lean#L1-L19) | FCPalomar · Copyright 2026 The Formal Conjectures Authors. Copyright 2026 Wentao Li. | [Apache 2.0](Papers/Shared/GraphTheory/LICENSE-Apache-2.0.txt) |
| [Hajnal–Szemerédi](Papers/Shared/GraphTheory/HajnalSzemeredi.lean#L1-L7) | Google DeepMind Formal Papers · PaperLib | [Apache 2.0](Papers/Shared/GraphTheory/LICENSE-Apache-2.0.txt) |
| [Scarf](Papers/Shared/Combinatorics/Scarf.lean#L1-L27) | Brouwer · Copyright (c) 2025 Math_XMUM. | [MIT](Papers/Shared/Combinatorics/Scarf.lean#L6-L26) |

[NOTICE.md](NOTICE.md) links to the original sources at the revisions used here. The licenses listed above apply to the respective third-party materials. They do not cover the paper or its abstract. No project-wide license has been specified.
