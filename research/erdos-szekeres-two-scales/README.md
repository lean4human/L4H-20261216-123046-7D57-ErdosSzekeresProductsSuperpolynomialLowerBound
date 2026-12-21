# Two exponents in Erdős–Szekeres products

For $r$ copies of a positive exponent $q$ and $s$ copies of $2q$, with $s>0$, Lean proves that the squared maximum modulus is
$$
4^r16^sleft(\frac{r+s}{r+2s}\right)^{r+s}
\left(\frac{s}{r+2s}\right)^s.
$$
For one copy of each exponent the squared maximum is $256/27$.

Set $w=z^q$ and $x=|1-w|^2/4$. Every $x$ between zero and one occurs on the unit circle. The factorization of $1-w^2$ and the unit-circle identity for $|1-w|^2+|1+w|^2$ give the squared modulus $4^r16^s x^{r+s}(1-x)^s$. The weighted arithmetic–geometric mean inequality gives the maximizing coordinate. An explicit unit complex number realizes that coordinate, and a unit $q$th root gives the maximizing $z$.

The draft also checks the exact maximum $2^n$ for tuples with a common odd ratio after division by one positive integer. The unrestricted conjecture still needs a lower bound across arbitrary tuples. [Registered source](https://github.com/lean4human/L4H-20261216-123046-7D57-ErdosSzekeresProductsSuperpolynomialLowerBound/blob/d5d05913ed61db1060ace2c92123e2ba7180fe81/README.md) · [Public discussion](https://github.com/lean4human/L4H-20261216-123046-7D57-ErdosSzekeresProductsSuperpolynomialLowerBound/issues/2)

## Verification

From the repository root, with the pinned Lean environment and mathlib cache available, run

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/erdos-szekeres-two-scales/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target CommonParity TwoScaleMaximum MixedScales; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The Lean 4.35.0 audit for `ErdosSzekeresProducts.exact_two_scale` reports `propext`, `Classical.choice` and `Quot.sound`.

Original research and exposition are provided under CC BY 4.0.
