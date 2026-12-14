# Unimodality of weak intervals in types A and B

Let $[u,v]$ be a nonempty interval in the right weak order. Write
$F_{u,v}(q)=\sum_{u\le x\le v}q^{\ell(x)-\ell(u)}$ and let $c_k$ be its
coefficient of degree $k$. Rank symmetry means $c_k=c_{d-k}$ for
$d=\ell(v)-\ell(u)$. Unimodality allows ties on both sides of the peak.

## What is proved

Each cell concerns **every** interval of the indicated kind in one group.
In type A, $n$ counts letters, so $S_n$ has Coxeter rank $n-1$ for $n\ge1$.
In type B, $n$ is the Coxeter rank.

| Intervals required to be unimodal | $S_n$ | $B_n$ |
| --- | --- | --- |
| All | iff $n\le11$ | iff $n\le5$ |
| Only those without rank symmetry | iff $n\le11$ | iff $n\le5$ |
| Only those with rank symmetry | proved for $n\le11$, open in general | iff $n\le7$ |

For instance, $B_6$ and $B_7$ have nonunimodal intervals, and **each** of
their nonunimodal intervals is asymmetric. Starting at $B_8$ there are
counterexamples of both kinds at every rank. A failed universal statement
only requires one counterexample.

The interval theorems are in the `WeakBruhat` namespace.

| Group | Hypothesis on $F_{u,v}$ | Theorem |
| --- | --- | --- |
| $S_n$ | none | [`allIntervalsUnimodal_iff_le_eleven`](../WeakBruhat/UnimodalEleven.lean) |
| $S_n$ | asymmetric | [`nonsymmetricIntervalsUnimodal_iff_le_eleven`](../WeakBruhat/UnimodalEleven.lean) |
| $S_n$ | symmetric | [`rankSymmetricUnimodal_allIntervals_le_eleven`](../WeakBruhat/UnimodalEleven.lean) |
| $B_n$ | none | [`allIntervalsUnimodalB_iff_le_five`](../WeakBruhat/TypeB/UnimodalThreshold.lean) |
| $B_n$ | asymmetric | [`nonsymmetricIntervalsUnimodalB_iff_le_five`](../WeakBruhat/TypeB/UnimodalThreshold.lean) |
| $B_n$ | symmetric | [`rankSymmetricUnimodal_allIntervalsB_iff_le_seven`](../WeakBruhat/TypeB/RankSymUnimodalSeven.lean) |

## Why the counterexamples settle infinitely many sizes

[`Intervals.lean`](../WeakBruhat/Intervals.lean) proves that $x\mapsto u^{-1}x$
gives $F_{u,v}=F_{1,u^{-1}v}$ in both types. Thus it suffices to check
principal lower intervals. Conversely, every such interval already occurs
among the intervals of the group.

Appending $r$ fixed points gives $w\oplus 1_r$. The direct-sum formula
multiplies the polynomial by $F_{1,1_r}=1$. Consequently a check at one size
implies the same universal statement at **every smaller size**, and a
counterexample retains its symmetry status and its valley at **every larger
size**.

Here the words give the upper endpoint $w$ in one-based notation. Each
valley lists three consecutive coefficients, starting at the specified rank.

| Group | $w$ | Degree | Ranks | Valley | Symmetry test |
| --- | --- | --- | --- | --- | --- |
| [$S_{12}$](../WeakBruhat/UnimodalRefutation.lean) | $(4,5,6,7,1,2,9,10,11,12,3,8)$ | 20 | 10–12 | $31,30,31$ | $c_8=26\ne31=c_{12}$ |
| [$B_6$](../WeakBruhat/TypeB/UnimodalSix.lean) | $(4,6,1,2,-5,3)$ | 15 | 7–9 | $9,8,9$ | $c_7=9\ne8=c_8$ |
| [$B_8$](../WeakBruhat/TypeB/RankSymmetricRefutation.lean) | $(1,5,6,8,2,3,-7,4)$ | 22 | 10–12 | $19,18,19$ | $w=w^{-1}$ implies rank symmetry |

The $B_6$ definition uses the inverse word $(3,4,6,1,-5,2)$. Its lower
interval has 85 elements. The one in $B_8$ has 250. The two signed rank
sequences are certified by `rank_sequence_permB6` and
`rank_sequence_permB8Valley`. The existing $B_9$ example remains a separate
example.

The following existence theorems include both directions.

- `exists_nonsymmetric_nonunimodal_iff_ge_twelve` in $S_n$
- `exists_nonsymmetric_nonunimodalB_iff_ge_six` in $B_n$
- `exists_rankSymmetric_not_unimodalB_iff_ge_eight` in $B_n$

The twelve-letter counterexample cannot decide the type A question under
rank symmetry. Its extensions all have $c_8\ne c_{12}$.

## How coverage is certified

The finite checks are universal proofs about the last positive sizes.
They do not assume that a pattern observed in smaller groups continues.

| Check | Outer indices | Cases per index | Total upper endpoints |
| --- | ---: | ---: | ---: |
| $S_{11}$, unrestricted | $10!$ | 11 positions for the minimum | 39,916,800 |
| $B_5$, unrestricted | $5!$ | $2^5$ sign choices | 3,840 |
| $B_7$, symmetric implication | $7!$ | $2^7$ sign choices | 645,120 |

**Ordinary permutations.** Remove the minimum of the inverse word.
[`exists_put`](../WeakBruhat/MinimumInsertion.lean) recovers that word by
inserting the minimum into one of eleven gaps. [`key_lt`](../WeakBruhat/InversionCode.lean)
bounds the inversion code of the remaining ten letters by $10!$.
[`test_sound`](../WeakBruhat/GapVerification.lean) applies a checked row
to any such word. It needs coverage, so no assumption about the number
of distinct rank polynomials enters the proof.

**Signed permutations.** [`covers`](../WeakBruhat/TypeB/SignedBatchCheck.lean)
locates the absolute permutation of the inverse and its sign choice in a
checked batch. In $B_5$ all rows pass the unconditional check. In $B_7$
a batch that fails the quick check is examined row by row. The second test
accepts either a first half weakly increasing to the middle or a mismatch
between reflected coefficients. For a palindromic row the latter is
impossible.

**Arithmetic and trust.** The recurrences compute evaluations at a power
of two. Coefficient bounds, including the [Mahonian bound](../WeakBruhat/MahonianBound.lean)
for $S_{11}$, justify recovering the coefficients and testing adjacent
differences in parallel. A descent followed by a later ascent excludes
unimodality. [`unimodal_of_noDips`](../WeakBruhat/TypeB/SignedBatchCheck.lean)
proves the sufficient test used by both types.

The meta programs propose tables. Each required table is checked against
the recurrence, beginning at the empty word. In particular,
[`verified9`](../WeakBruhat/UnimodalTen.lean) certifies the table used for
eleven letters. The [ten segments](../WeakBruhat/Eleven) cover
$[j\cdot9!,(j+1)\cdot9!)$ for $0\le j<10$. The lemma `Code.split`
joins adjacent ranges. [`checked10`](../WeakBruhat/UnimodalEleven.lean)
requires the resulting range to start at zero and have length $10!$.
All reductions used to certify the tables and checks run through Lean's
kernel. There is no external data file to trust.

## Checking the proofs

Start in the repository root with the pinned Lean and Mathlib versions.

```sh
lake exe cache get
# Inspect the three counterexamples without replaying the eleven-letter check.
lake --wfail build WeakBruhat.UnimodalRefutation WeakBruhat.TypeB.RankSymmetricRefutation
# Check both type B thresholds.
lake --wfail build WeakBruhat.TypeB.RankSymUnimodalSeven
# Check the eleven-letter threshold, then the complete library and axiom reports.
lake --wfail build WeakBruhat.UnimodalEleven
lake --wfail build WeakBruhat
lake env lean scripts/check_axioms.lean
```

Allow several hours for a cold eleven-letter build. The generated
`NineTable.olean` alone occupies about 1.3 GB. The parts are arranged in
three chains to limit simultaneous checks. Lake can reuse completed parts
after an interruption. The [axiom audit](../scripts/check_axioms.lean)
includes both the interval theorems and the three existence theorems.
