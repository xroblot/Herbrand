# Herbrand

A formalization in Lean 4 / Mathlib of Herbrand's theorem on the class group of `ℚ(ζ_p)`.

Let `p` be an odd prime and `i` an odd integer with `3 ≤ i ≤ p - 2`. If the `ω^i`-component of
the `p`-part of the class group of `ℚ(ζ_p)` is nontrivial, where `ω` is the Teichmüller
character, then `p` divides the numerator of the Bernoulli number `B_{p-i}`.

## Status

The project is starting. It builds on Stickelberger's theorem, from the Mathlib pull request
[#46022](https://github.com/leanprover-community/mathlib4/pull/46022): Mathlib is pinned on
that branch until it is merged.

## License

This project is released under the [Apache 2.0 license](LICENSE), the same license as
Mathlib.
