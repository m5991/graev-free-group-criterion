# A criterion for the free Abelian group with the Graev metric to be zero-dimensional

A space is *zero-dimensional* if it has a base of clopen (closed and open) sets. For a metric ρ ≤ 1 on a
set X, the Graev extension is the largest invariant metric on the free Abelian group A(X) that extends the
metric on X ∪ {0} which is ρ on X and gives the neutral element 0 the distance 1 from every point of X; we
use it cut off at 1, which gives the same topology. O. V. Sipacheva, *Nonequality of dimensions for metric
groups* (Topology Appl. 155 (2008), 2063–2083, [arXiv:math/0606146](https://arxiv.org/abs/math/0606146))
asks when such groups are zero-dimensional (Problem 1).

**This folder completes the main part of this repository,
[graev-free-group-criterion](https://github.com/m5991/graev-free-group-criterion); it is not the answer to
a new question.** The main part proves the criterion below for the free group F(X) and only sketches it for
A(X). Here the Abelian case is proved in full and in Lean.

**What is proved**

* **Theorem 1 (criterion).** Let ρ ≤ 1 be a metric on X. The free Abelian group A(X) with the Graev
  extension of ρ is zero-dimensional if and only if there is a number C such that for every s > 0 some
  clopen subset U of X × X satisfies {ρ ≤ s} ⊂ U ⊂ {ρ < Cs}.
* **Corollary 2.** For a metric ρ ≤ 1, the free group F(X) with the Graev extension of ρ is
  zero-dimensional if and only if A(X) with the Graev extension of ρ is.
* **Corollary 3.** Every Hausdorff uniformity with a countable base of sets that are clopen in X × X is
  induced by a metric ρ ≤ 1 for which A(X) and F(X) with the Graev extension of ρ are both
  zero-dimensional.

**What this answers.** Problem 1 of the paper asks if the free (Abelian) group with the Graev metric is
zero-dimensional whenever the uniformity of the metric has a countable base of clopen sets. The answer is
no ([graev-metric-not-zero-dimensional](https://github.com/m5991/graev-metric-not-zero-dimensional)); that
repository proves that the condition in Theorem 1 is necessary, for A(X) and for F(X), and asks if it is
sufficient. Theorem 1 says yes for A(X); for F(X) this is in graev-free-group-criterion. So for metrics ρ
≤ 1 the question "for which metrics is the group zero-dimensional" has the same exact answer for both
groups. We found no earlier proof of Theorem 1 or of Corollary 2. For A(X), Corollary 3 was known with
other metrics
([complete-space-in-zero-dimensional-group](https://github.com/m5991/complete-space-in-zero-dimensional-group)).

* [PROOF.md](PROOF.md): the complete written proof for A(X), about five pages.
* [GraevGroupCriterion.lean](GraevGroupCriterion.lean): Lean 4 with Mathlib:
  `GraevZeroDim.zeroDimensional_graev_iff` (Theorem 1), `GraevZeroDim.zeroDimensional_free_iff_graev`
  (Corollary 2), `GraevZeroDim.exists_metric_zeroDimensional_both` (Corollary 3). The file contains the
  file of graev-free-group-criterion, on which Corollaries 2 and 3 depend.

## The idea in a few words

An element of A(X) is given by a finite multiset of letters x or −x. For t ≤ 1 its Graev norm is less than
t if and only if one can divide all letters into pairs, a letter x with a letter −y at the cost ρ(x,y),
with a total cost less than t. To get a clopen neighbourhood of the neutral element one needs a rule that
decides, in a way that does not change under small changes of the multiset, whether it "is small". The
rule is that of graev-free-group-criterion: replace ρ by a rounded cost q with ρ ≤ q ≤ Kρ that is locally
constant off the diagonal with values C/2ⁿ; take budgets r₀ > r₁ > …, each a small fixed fraction of the
one before; go through the budgets from a small one to r₀, and in every round remove as many letters as
possible by pairs whose total cost is less than the budget. The element is "small" if the empty multiset
can be reached in this way. For A(X) the pairs need not avoid crossing, which makes some steps easier than
for F(X).

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | Theorem 1 and Corollaries 2 and 3. They are formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | That the norm of the Lean file is the usual Graev norm: `gnorm` is defined on the finitely supported integer functions on X as the infimum of 1 and of the sums of ρ(x_i,y_i) over all ways to write the element as a sum of elements x_i − y_i (the same definition as in graev-metric-not-zero-dimensional, see section 1 of its PROOF.md), and that this is the minimum of 1 and the usual Graev norm (section 1 of PROOF.md); for the free group see graev-free-group-criterion. The remarks in section 8 of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. The problem is quoted from the arXiv version of the paper, not from the printed page. nanoda checks the proofs of the named theorems and of everything they use, not the other declarations of the file. That we found no earlier proof does not show that there is none: the Russian papers of V. K. Bel'nov (1972–1978) and of O. V. Sipacheva and V. V. Uspenskii (1987) were not read, and no new search was made for this note beyond the search of 30 December 2026 for graev-free-group-criterion. |

In the Lean file "zero-dimensional" is Mathlib's `ZeroDimensionalSpace`, the free Abelian group of Y is `Y
→₀ ℤ` with the topology of the norm `graevNorm Y` (`mem_nhds_graev`), and the condition of Theorem 1 is
the definition `Separated`.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run.

## What is not ours

**The question** is from Sipacheva's paper. **The method** (the rounded cost, the rounds with budgets) and
the statement of Theorem 1 as a sketch are from our repository graev-free-group-criterion (30 December
2026); that the condition is necessary, and the definition of the Graev norm in Lean, are from
graev-metric-not-zero-dimensional; the file NOTICE lists the copied parts. For strongly zero-dimensional
spaces the groups are zero-dimensional for every metric (for F(X): V. K. Bel'nov, 1976); the criterion
contains this case.

**What is new**, as far as we know: the complete proof of the criterion for the free Abelian group, and
with it Corollary 2.

## How this was made

AI agents did all of the work, on 30 December 2026. The method was found for the free group by a helper
agent (model gpt-6.3-astra, by OpenAI). An agent (model claude-fable-5.2, by Anthropic) wrote the sketch
for the Abelian case, a helper of the same model wrote the Lean proof for multisets, and the first agent
wrote these texts. A fresh run of gpt-6.3-astra got only the written proof and tried to break it; it found
no error in the theorem, and one wrong sentence about the normalization of the norm, which is corrected.
No human mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
