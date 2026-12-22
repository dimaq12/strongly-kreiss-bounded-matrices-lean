# Strongly Kreiss bounded matrices, in Lean 4

Lean 4 formalisation accompanying the note *Strongly Kreiss bounded matrices: linear growth in the
dimension, the constant one, and Cayley transforms* (`paper/`).

Author: Dmitry Serikov

## Background

C. Deng, E. Lorist and M. Veraar ([arXiv:2311.01436](https://arxiv.org/abs/2311.01436)) asked for the
best exponent `θ` in `‖T^m‖ ≤ C d^θ` for strongly Kreiss bounded operators on `d`-dimensional spaces.
E. Lorist, M. Meyries and M. Veraar answered the question
([arXiv:2608.06272](https://arxiv.org/abs/2608.06272), Theorem 1.6): no exponent below `1` is
possible, even for the Euclidean norm, and `1` is possible by the Kreiss matrix theorem. Thus the
optimal exponent is `1`; the note adds statements at the endpoint, better constants, and formal
proofs.

## Results

`ExpBound T K` means `‖exp(zT)‖ ≤ K e^|z|` for all complex `z`, which is the same as strong Kreiss
constant at most `K`.

| Declaration | Statement |
|---|---|
| `resolventBound_iff_expBound` | the resolvent form and the exponential form of the strong Kreiss condition are equivalent with the same constant (known) |
| `ellOne_linear_growth` | on `ℓ¹_d`, for every `δ > 0`: an operator with strong Kreiss constant at most `3 + δ`, all powers bounded by `2d - 1`, and `‖T^N‖ = 2d - 1` for some `N` |
| `exists_renorming` | every strongly Kreiss bounded operator has strong Kreiss constant one in an equivalent norm |
| `linear_growth_constant_one` | a `d`-dimensional normed space and an operator with strong Kreiss constant one (equivalently Kreiss constant one) and `‖T^N‖ ≥ (2d - 1)/(3 + δ)` (quantitative form of Crabb's failure of the power inequality on normed spaces) |
| `expBound_one_iff`, `norm_pow_le_two_of_expBound_one` | on a Hilbert space strong Kreiss constant one means numerical radius at most one, and then `‖T^m‖ ≤ 2` for all `m` (classical: Lumer-Phillips, Berger, Pearcy) |
| `hilbert_polynomial_growth` | Theorem 1.6 of Lorist, Meyries and Veraar with `6 + δ` in place of `50` |
| `hilbert_growth_above_one` | for every `K > 1`: matrices in `M_{2n}(ℂ)` with strong Kreiss constant at most `K` and a power of norm at least `((n+1)/2)^a`, `a = (K-1)/(K+5+δ)` |
| `cayley_strong_kreiss_growth` | Theorem 1.4(i) of Lorist, Meyries and Veraar with the constant `8` for the semigroups and `2π` for the Kreiss constants of the Cayley transforms |

## Scope

Quoted, not formalised: the upper bound `‖T^m‖ ≤ e d K` of the Kreiss matrix theorem; the version of
the first growth theorem for `ℓ^∞_d`.

Not treated: the lower bound for the powers of the Cayley transforms of one infinite-dimensional
generator (Theorem 1.4(ii) of arXiv:2608.06272) and Corollary 1.5 there on the Crank-Nicolson scheme.
Their theorem on the doubly logarithmic growth of `exp(tA⁻¹)` (Theorem 1.2(ii)) is formalised in the
author's library on Hilbert space inverse generators (see below) and is not repeated here.

## Origin of the code

The modules `BinomialCoefficients`, `PrefixBound`, `BlockCalculus` and `Variation`, the first part of
`AlternatingMultiplier`, most of `InverseBlocks` and the first lemmas on `cayEv` in `CayleyBlocks` are
identical to v1.0.0 of the author's library accompanying *Separated constants for the Hilbert space
inverse generator problem and Cayley transforms without strong Kreiss bounds*
([10.5281/zenodo.25546726](https://doi.org/10.5281/zenodo.25546726)). The author's library
[10.5281/zenodo.25236980](https://doi.org/10.5281/zenodo.25236980) (v1.0.3) contains an earlier formal
proof of the exponential form of Theorem 1.6 with `195` in place of `50`; it is not used here.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (revision `a6aa384`) develops Kreiss constants
(`Analysis/Normed/Algebra/Kreiss.lean`), Ritt operators (`Analysis/Normed/Algebra/Ritt.lean`),
power-boundedness (`Analysis/Normed/Operator/PowerBounded.lean`), Cayley transforms
(`Analysis/InnerProductSpace/Contraction/Cayley.lean`) and semigroups (`Analysis/Semigroups/`); the
strong Kreiss condition and `numericalRange` were not found there, and Tau Ceti is not imported here.
No other Lean development was used.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` prints the axioms of all 219 public declarations; only `propext`,
`Classical.choice` and `Quot.sound` occur. The same 219 names are annotated in the paper and found in
the compiled environment:

```bash
lake env lean scripts/EnvironmentInventory.lean > env.txt
python3 scripts/declaration_inventory.py --env env.txt
```

`scripts/verify_strong_kreiss_matrices.py` (Python with `numpy` and `mpmath`) checks the estimates
numerically on finite samples and writes the accompanying JSON report.

## License

Apache-2.0
