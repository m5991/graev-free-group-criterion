# A criterion for the free group with the Graev metric to be zero-dimensional

A space is *zero-dimensional* if it has a base of clopen (closed and open) sets, and *strongly
zero-dimensional* if any two disjoint closed sets are separated by a clopen set. For a metric ρ ≤ 1 on a
set X, the Graev extension is the largest metric on the free group F(X) that is invariant under left and
right translations and extends the metric on X ∪ {e} which is ρ on X and gives the neutral element e the
distance 1 from every point of X. O. V. Sipacheva, *Nonequality of dimensions for metric groups* (Topology
Appl. 155 (2008), 2063–2083, [arXiv:math/0606146](https://arxiv.org/abs/math/0606146)) asks when such
groups are zero-dimensional (Problems 1 and 4).

**What is proved**

* **Theorem 1 (criterion).** Let ρ ≤ 1 be a metric on X. The free group F(X) with the Graev extension of ρ
  is zero-dimensional if and only if there is a number C such that for every s > 0 some clopen subset U of
  X × X satisfies {ρ ≤ s} ⊂ U ⊂ {ρ < Cs}.
* **Theorem 2.** Every Hausdorff uniformity with a countable base of sets that are clopen in X × X is
  induced by a metric ρ ≤ 1 for which F(X) with the Graev extension of ρ is zero-dimensional.
* **Theorem 3.** There is a complete metric space X that is not strongly zero-dimensional, such that F(X)
  with the Graev metric is zero-dimensional.

**Added later on 30 December 2026:** the same criterion for the free *Abelian* group, with a complete proof
and a Lean file, is in the folder [abelian](abelian/README.md). So for a metric ρ ≤ 1 the free group with
the Graev metric is zero-dimensional if and only if the free Abelian group is. Where the text below calls
the Abelian case a sketch, that folder now replaces the sketch.

**What this answers.** Problem 1 of the paper asks if the free (Abelian) group with the Graev metric is
zero-dimensional whenever the uniformity of the metric has a countable base of clopen sets. The answer is
no ([graev-metric-not-zero-dimensional](https://github.com/m5991/graev-metric-not-zero-dimensional)); that
repository proves that the condition in Theorem 1 is necessary and asks if it is sufficient, and if every
such uniformity has at least one good metric for the free group. Theorem 1 and Theorem 2 say yes to both.
Problem 4 (section 4 of the paper, p. 19 of the arXiv version):

> Is it true that if (X, ρ) is a complete metric space with metric ρ, G_ρ(X) is the free (Abelian) group
> of X metrized by the Graev extension of ρ, and ind G_ρ(X) = 0, then dim X = 0?

For free Abelian groups the answer is no
([complete-space-in-zero-dimensional-group](https://github.com/m5991/complete-space-in-zero-dimensional-group)).
**Theorem 3 gives the answer no for free groups too**: a nonempty metrizable group with a base of clopen
sets has ind = 0, and a metrizable space with dim = 0 is strongly zero-dimensional. We found no earlier
proof that the condition in Theorem 1 is sufficient, and none of Theorems 2 and 3.

* [PROOF.md](PROOF.md): the complete written proof, about five pages.
* [GraevFreeGroupCriterion.lean](GraevFreeGroupCriterion.lean): the three theorems in Lean 4 with Mathlib:
  `GraevZeroDim.zeroDimensional_free_iff`, `GraevZeroDim.exists_metric_zeroDimensional`,
  `GraevZeroDim.exists_complete`.

## The idea in a few words

An element of the free group is given by a list of letters x or x⁻¹. For t ≤ 1 its Graev norm is less than
t if and only if one can pair all letters of the list, a letter x with a letter y⁻¹ at the cost ρ(x,y),
such that the pairs do not cross and the total cost is less than t. A small element can be a very long
list, for example a conjugate of a small element. To get a clopen neighbourhood of the neutral element one
needs a rule that decides, in a way that does not change under small changes of the list, whether a list
"is small".

The rule: replace ρ by a rounded cost q with ρ ≤ q ≤ Kρ that is 0 on the diagonal and, off the diagonal,
locally constant with values C/2ⁿ; such a q exists because of the condition in Theorem 1. Take budgets r₀
> r₁ > r₂ > …, each a small fixed fraction of the one before. Start with the reduced list of the element
and with a small budget r_j, and go through the budgets r_j, r_{j−1}, …, r₀. In every round remove as many
letters as possible by pairs whose total cost is less than the budget, and continue with any list of the
least length that can be reached (these lists are not reduced again). The element is "small" if for all
large j the empty list can be reached in this way.

Near a fixed element f with the reduced list P this works because of two facts. All earlier rounds
together cost much less than the budget of one round. And if a list is very close to P, then one can
remove letters at a small cost so that a copy of P remains, and with a budget of this size one cannot
remove more. So after one suitable round every list that is left is a copy of P with slightly moved
letters, whatever was removed before, and from then on only finitely many comparisons "cost < budget"
matter. The budgets are chosen so that no such comparison is an equality.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | Theorems 1, 2 and 3 for the free group. They are formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | That the norm of the Lean file is the usual Graev norm: `freeNorm` is defined as the largest seminorm on the free group that is invariant under conjugation, is at most 1 on the generators and satisfies N(xy⁻¹) ≤ ρ(x,y) (the same definition as in graev-metric-not-zero-dimensional, see section 1 of its PROOF.md). The remarks in section 8 of PROOF.md, among them the same criterion for the free Abelian group. |
| Not checked | No mathematician has reviewed the text yet. The problems are quoted from the arXiv version of the paper, not from the printed page. nanoda checks the proofs of the three theorems and of everything they use, not the other declarations of the file. That we found no earlier proof does not show that there is none: the Russian papers of V. K. Bel'nov (1972–1978) and of O. V. Sipacheva and V. V. Uspenskii (1987) were not read. |

In the Lean file "zero-dimensional" is Mathlib's `ZeroDimensionalSpace`, and the topology of the free
group is `freeTopology`, the group topology in which the sets {N < ε} are a base at the neutral element.
The condition of Theorem 1 is the definition `Separated`. In Theorem 2 the assumption is written in two
parts: the uniformity has a countable base, and every entourage contains a clopen entourage.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run.

## What is not ours

**The questions** are from Sipacheva's paper. She proved there a criterion formulated by A. S. Mishchenko:
a space can be embedded into a zero-dimensional metrizable group if and only if it has a uniformity as in
Theorem 2 (the group is a free Abelian group with a topology that is given by entourages).

**Earlier steps.** That the condition of Theorem 1 is necessary, the definitions of the Graev norm in
Lean, and the complete space of Theorem 3 are from our repositories graev-metric-not-zero-dimensional and
complete-space-in-zero-dimensional-group (30 December 2026); the corresponding parts of the Lean file are
copied from them; the file NOTICE lists them. The space is a variant of a space of J. Kulesza (1990); see
there for the credits. For strongly zero-dimensional spaces the free group is zero-dimensional for every
metric by a theorem of V. K. Bel'nov (1976); the criterion contains this case (PROOF.md, section 8).

**The metric of Theorem 2** is the usual one from the metrization theorem for uniform spaces (the lemma of
A. H. Frink); the same construction is in complete-space-in-zero-dimensional-group, there followed by a
fourth root, which is not needed here.

**What is new**, as far as we know: that the condition is sufficient (the rounds with budgets), Theorem 2
and Theorem 3. The sketch for free Abelian groups in section 8 of PROOF.md is not one of the results.

## How this was made

AI agents did all of the work, on 30 December 2026. An agent (model claude-fable-5.2, by Anthropic) posed
the task, found that the method of the Abelian case (greedy matchings) fails for free groups, and gave it
to two helper agents. One of them (model gpt-6.3-astra, by OpenAI) found the proof with the rounds. The
first agent read it line by line, and a further agent that had not taken part (model claude-opus-5.6, by
Anthropic) got only the written proof and tried to refute it, also with a numerical test; both found no
error. The first agent and helpers of the same model wrote the Lean file and these texts. Finally a fresh
run of gpt-6.3-astra got this text, the proof, the Lean file and the paper, compared the Lean statements
with the questions and read the proof again; it found no error in the theorems, and its corrections to the
wording are worked in. A helper (model claude-sonnet-5.6, by Anthropic) searched for earlier proofs. No
human mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
