# Unimodality of weak intervals in type B

For a nonempty interval $[u,v]$ of the right weak order on $B_n$, let

$$
F_{u,v}(q)=\sum_{u\le x\le v} q^{\ell_B(x)-\ell_B(u)}.
$$

Write $c_i$ for the coefficient of $q^i$ and $d=\ell_B(v)-\ell_B(u)$.
Rank symmetry means $c_i=c_{d-i}$ for all $0\le i\le d$.
Unimodality allows ties on either side of a peak.

## Two sharp thresholds

Each row asks whether **every** interval in the indicated class is unimodal.
All theorem names are in the `WeakBruhat` namespace.

| Intervals in $B_n$ | Exact range | Theorem |
| --- | --- | --- |
| All | $n\le5$ | [`allIntervalsUnimodalB_iff_le_five`](../WeakBruhat/TypeB/UnimodalThreshold.lean) |
| Rank-asymmetric | $n\le5$ | [`nonsymmetricIntervalsUnimodalB_iff_le_five`](../WeakBruhat/TypeB/UnimodalThreshold.lean) |
| Rank-symmetric | $n\le7$ | [`rankSymmetricUnimodal_allIntervalsB_iff_le_seven`](../WeakBruhat/TypeB/RankSymUnimodalSeven.lean) |

In $B_6$ and $B_7$, nonunimodal intervals exist and every one of them is
asymmetric. From $B_8$ onward, both symmetric and asymmetric counterexamples
exist at every rank.

## First counterexamples

The table gives the upper endpoints $w$ of the principal intervals
$[1,w]$ in one-based signed notation. Each valley consists of three
consecutive coefficients.

| Group | $w$ | Size of $[1,w]$ | Degree | Ranks | Valley |
| --- | --- | ---: | ---: | --- | --- |
| [$B_6$](../WeakBruhat/TypeB/UnimodalSix.lean) | $(4,6,1,2,-5,3)$ | 85 | 15 | 7–9 | $9,8,9$ |
| [$B_8$](../WeakBruhat/TypeB/RankSymmetricRefutation.lean) | $(1,5,6,8,2,3,-7,4)$ | 250 | 22 | 10–12 | $19,18,19$ |

At rank six, the reflected coefficients $c_7=9$ and $c_8=8$ differ.
At rank eight, $w=w^{-1}$ implies rank symmetry by reversal of the
rank polynomial. The two complete sequences are certified by
`rank_sequence_permB6` and `rank_sequence_permB8Valley`.

## Why the proof covers all ranks

1. [`rankGenIntervalB_eq_lower`](../WeakBruhat/Intervals.lean) uses
   $x\mapsto u^{-1}x$ to show $F_{u,v}=F_{1,u^{-1}v}$. It therefore
   suffices to check principal lower intervals.
2. The [direct-sum formula](../WeakBruhat/TypeB/Separable.lean) gives
   $F_{1,w\oplus 1_r}=F_{1,w}$ for any number of appended positive fixed
   points. Hence a universal result descends to every smaller rank.
   A counterexample keeps its symmetry status and its valley at every
   larger rank.
3. The two positive boundary cases are [unimodality in $B_5$](../WeakBruhat/TypeB/UnimodalFive.lean)
   and [the symmetry implication in $B_7$](../WeakBruhat/TypeB/RankSymUnimodalSeven.lean).
   The two witnesses above give the opposite bounds.

The converse directions for existence are included in
`exists_nonsymmetric_nonunimodalB_iff_ge_six` and
`exists_rankSymmetric_not_unimodalB_iff_ge_eight`.

## Coverage and trust

| Check | Absolute permutations | Sign choices per permutation | Upper endpoints |
| --- | ---: | ---: | ---: |
| $B_5$ | $5!$ | $2^5$ | 3,840 |
| $B_7$ | $7!$ | $2^7$ | 645,120 |

[`covers`](../WeakBruhat/TypeB/SignedBatchCheck.lean) locates the absolute
word of the inverse and its sign choice in a checked batch. The
[recurrence](../WeakBruhat/TypeB/SignedRecurrence.lean) computes the
polynomials at a power of two. Coefficient bounds justify extracting
the coefficients from these evaluations. The
[table generator](../WeakBruhat/TypeB/SignedTables.lean) proposes data
which Lean checks against the recurrence starting at the empty word.

For $B_5$ the unconditional test excludes a descent followed by a later
ascent. For $B_7$ any batch that fails the fast test is checked row by
row. A row passes if the first half increases weakly to the middle or
if two reflected coefficients differ. For a symmetric polynomial only
the first alternative is possible, and reflection then gives unimodality.
Lean's kernel checks the reductions. The proof uses no external data files.

## Checking the proofs

Run the commands from the repository root with the pinned toolchain.

```sh
lake exe cache get
# Inspect just the two witnesses.
lake --wfail build WeakBruhat.TypeB.RankSymmetricRefutation
# Check the threshold for all intervals, then the one under rank symmetry.
lake --wfail build WeakBruhat.TypeB.UnimodalThreshold
lake --wfail build WeakBruhat.TypeB.RankSymUnimodalSeven
# Verify the entire library and audit its theorem dependencies.
lake --wfail build WeakBruhat
lake env lean scripts/check_axioms.lean
```

The default build includes both type B thresholds. The rank-seven
check is the larger computation. The [axiom audit](../scripts/check_axioms.lean)
covers both thresholds, the two existence theorems and the witness sequences,
as well as the full library.
