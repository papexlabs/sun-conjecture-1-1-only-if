# Sun's Conjecture 1.1 on series for 1/π: the "only if" direction fails as printed (Lean 4)

A Lean 4 proof, with Mathlib, that one direction of Conjecture 1.1 in Zhi-Wei Sun's
*New series for powers of π and related congruences* (Electronic Research Archive 28 (2020),
1273–1342, [doi:10.3934/era.2020070](https://doi.org/10.3934/era.2020070)) does not hold as it is
printed. Papex Labs, 2 December 2026.

The background is in the post
[LuminaBench and GPT-6.2 Astra on Sun's 1/π series conjectures: what the Lean proofs refute](https://papex.org/blog/sun-pi-series-conjectures-luminabench-lean-counterexamples).

## What is proved

Conjecture 1.1 says, for an integer sequence a(0), a(1), … and integers b, c, m under some
conditions, that two statements are equivalent:

- (I) the series Σ (bk + c)·a(k)/m^k has a value (λ₁√d₁ + … + λᵣ√dᵣ)/π with nonzero rational λᵢ,
  equation (1.98);
- (II) there are constants such that the sum of the first p terms satisfies the congruence (1.99)
  modulo p² at every admissible prime p.

[LuminaBench/solved-conjectures](https://github.com/LuminaBench/solved-conjectures/tree/34d19249b6321fad94bbf00eae7a2add0cceebee/solves/ramanujan-criterion)
contains a Lean proof that the equivalence fails, with a sequence for which (II) holds and (I)
does not. This repository proves the other half: there is a sequence, meeting every condition of
the printed conjecture, for which (I) holds and (II) does not.

`Spec.lean` is the statement alone. It is the statement of
`solves/ramanujan-criterion/Spec.lean` in LuminaBench/solved-conjectures at commit `34d19249`
with one change: the connective between (I) and (II), `↔` there, is `→` here. `Proof.lean` is the
same statement proved as `theorem result`.

## The sequence

Take b = c = 1, m = 2, r = 1, d₁ = 1 and x = 1/π. Put h(n) = 2n²(n + 1)/2^n and let z(n) be
x/h(n) rounded down. The partial sums S(n) = Σ_{k<n} (k + 1)·a(k)/2^k are set to

    S(0) = 0,   S(1) = 1,   S(n) = h(n)·z(n) + (n + 2)/2^(n − 1)   for n ≥ 2.

Then a(0) = a(1) = 1 and a(k) = (k + 1)(k + 2)·z(k + 1) − 2k²·z(k) − 1 for k ≥ 2, all integers.
(`Proof.lean` writes a(1) as 1 + 6·z(2); z(2) = 0 for x = 1/π.)
The series converges absolutely to 1/π, which is (I) with λ₁ = 1. For a prime p > 3,
2^(p − 1)·S(p) = p²(p + 1)·z(p) + p + 2, so S(p) is 2 modulo p, while (1.99) needs S(p) to be 0
modulo p at every admissible prime (p > 3, p odd, the constants p-adic integers), whatever
constants are chosen. The proof uses one prime larger than the constants' denominators. Every
member of the family that the journal's wording excludes has a(1) divisible by 4; here a(1) = 1
(the proof uses only that a(1) is odd).

The rounding construction is the one LuminaBench's entry `prime-sum-normalization` uses for
Conjecture 1.3, with a different explicit term.

## Checking

Needs [elan](https://github.com/leanprover/elan) (it installs Lean 4.33.1 from `lean-toolchain`).

    lake exe cache get
    lake env lean -DwarningAsError=true Spec.lean
    lake env lean -DwarningAsError=true Proof.lean

The first command downloads Mathlib (revision `0df444a360eaa60ab8c11dca51a86af692955474`) and its
prebuilt files. The last one prints the statement and ends with

    'result' depends on axioms: [propext, Classical.choice, Quot.sound]

`lean-run.log` is our run of 2 December 2026 on a Mac (arm64): the command lines, the exit codes
and the statement as Lean prints it for both files. `SHA256SUMS` lists the Lean, build and check
files.

`check/other_direction.py` is a separate numerical check in exact arithmetic (Python 3, standard
library only): 1,500 coefficients, the value of 1/π from Chudnovsky's formula, and S(p) modulo p
at the 237 primes from 5 to 1,499.

    python3 -I check/other_direction.py

## What this does and does not show

- The statement is about the conjecture as printed in the journal, which is stated for every
  integer sequence. The arXiv wording (1911.05456v10) has weaker conditions (bm ≠ 0, no excluded
  family), and the same sequence meets them; that part is a reading, not a second Lean statement.
- The sequence here is made for the purpose. Nothing here concerns the series the paper studies
  or its 117 conjectural series.
- The Lean statement inherits the encodings of LuminaBench's statement: absolute convergence
  (`Summable`) for "converges", "p does not divide the denominator" for p-adic integrality, a
  congruence modulo p² between rationals written as (X − Y)·v = p²·u with p not dividing v, and
  the Jacobi symbol at a prime for the Legendre symbol.
- A Lean proof settles the statement written in Lean. That the statement matches the printed
  conjecture is a reading. Lean's Comparator tool was not run.
- This is not peer review.

## How it was made

The construction, the Lean proof and the numerical check were written with Claude, an Anthropic
model, in a Papex Labs session, and compiled by Papex Labs. `Proof.lean` adapts definitions and
lemmas from three entries of LuminaBench/solved-conjectures (`prime-sum-normalization`,
`nonzero-prime-truncation-lift`, `ramanujan-criterion`), which is under the MIT License; the
file headers say so.

## Licence

MIT, see `LICENSE`.
