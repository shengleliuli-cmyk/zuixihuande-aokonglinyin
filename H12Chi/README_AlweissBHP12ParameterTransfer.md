# AlweissBHP12ParameterTransfer

## Scope

This Lean file checks the exact real-parameter correspondence between:

- Baker--Harman--Pintz (BHP), *The Difference Between Consecutive Primes, II*, Lemma 12; and
- Alweiss--Luo, *Bounded gaps between primes in short intervals*, Lemma 5.9.

The file verifies only parameter identities. It does not formalize either analytic lemma.

## Parameter matching

Use the same short-interval exponent:

`delta_AL = theta_BHP`.

For the same integer index `h`, the intervals `I_h` coincide. The shifted exponent is

`alphaStar = max ((2*h*(1-delta)-alpha)/(2*h-1),
                 (2*(h-1)*delta+alpha)/(2*h-1))`.

The beta upper bound is exactly

`min ((3*delta+1-4*alphaStar)/2,
      (3+delta-4*alphaStar)/5) - 2*eps`.

The roughness exponent is exactly

`nu(alpha) = min (2*(delta-alpha)/(2*h-1), (36*delta-17)/19)`.

These formulas agree with the BHP formulas after `delta = theta`.

## Analytic application conditions not proved here

Alweiss--Luo Lemma 5.9 states its conclusion for

`c(k) = sum_{m*n*l=k, m~M, n~N} a_m b_n psi(l, x^nu)`

with `M,N` of bounded product type and `nu <= nu(alpha)`. Its output is the character-averaged short-interval error estimate (5.9), via Lemma 5.7.

The following checks remain outside this parameter file:

1. Confirm the exact identification of the H12 coefficient sequence with this `c(k)` sequence, including all coefficient supports and the local `x` variable.
2. Match the interval-length variable in Alweiss--Luo to the H12 short-interval length. If the interval length is `Y=x^(theta+eps_B)`, choose `delta=theta` and `eta=eps_B/2`; then the modulus cap `Y*x^(-delta-eta)` has exponent `eps_B/2`.
3. Prove the asymptotic absorption `(log x)^B <= x^(eps_B/2)` for sufficiently large `x`.
4. Convert the primitive-character average in (5.9) to the exact all-character statement required. The final coefficient support must be checked to be rough enough that imprimitive characters agree with their inducing primitive characters; this reduction must not be applied indiscriminately to intermediate sieve coefficients.
5. Check `Psi(T) >= 1` in the exact range used before removing the `Psi(T)` factor.

Alweiss--Luo's `bounded product type` is defined with a fixed number of prime variables `p_i ~ P_i`, with `P_i >= w` and product of the `P_i` at most `x`; this is the same structural condition as BHP type (2.4). The actual inputs must still be matched exactly.

## Domain limitation

Alweiss--Luo's section 5 assumes `delta >= 0.525`. This covers the target endpoint `theta = 0.525` and the range above it, but does not cover the small BHP range `0.524 < theta < 0.525`.

## Compile

`lake env lean H12Chi/AlweissBHP12ParameterTransfer.lean`

No claim of compilation in this environment is made.
