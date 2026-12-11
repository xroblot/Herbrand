# Proof of Herbrand's theorem

A (mostly) human formalization in Lean 4 / Mathlib of Herbrand's theorem on the class group of
`ℚ(ζ_p)`.

## The theorem

Let `p` be an odd prime, let `K = ℚ(ζ_p)` and let `A` be the `p`-part of its class group. The
Galois group `G = Gal(K/ℚ)` is isomorphic to `(ℤ/pℤ)ˣ` and acts on `A`, so `A` splits into
components `A(ω^i)` along the powers of the Teichmüller character `ω`.

**Theorem (Herbrand, 1932).** Let `i` be an odd integer with `3 ≤ i ≤ p - 2`. If the component
`A(ω^i)` is nontrivial, then `p` divides the numerator of the Bernoulli number `B_{p-i}`.

The theorem refines one direction of Kummer's criterion: if `p` divides the class number of
`ℚ(ζ_p)`, then `p` divides the numerator of one of `B_2, B_4, …, B_{p-3}`. Herbrand's theorem says
which Bernoulli number is responsible for each component. The converse, that `p ∣ B_{p-i}` forces
`A(ω^i) ≠ 0`, is Ribet's theorem (1976) and is not part of this project.

The [blueprint](https://xroblot.github.io/Herbrand/blueprint/) gives the details of the proof.

## Links

* [Blueprint](https://xroblot.github.io/Herbrand/blueprint/)
* [Blueprint as pdf](https://xroblot.github.io/Herbrand/blueprint.pdf)
* [Dependency graph](https://xroblot.github.io/Herbrand/blueprint/dep_graph_document.html)
* [Documentation pages for this repository](https://xroblot.github.io/Herbrand/docs/)

## Status

The project is starting. It builds on Stickelberger's theorem, from the Mathlib pull request
[#46022](https://github.com/leanprover-community/mathlib4/pull/46022).

## License

This project is released under the [Apache 2.0 license](LICENSE), the same license as
Mathlib.

## Acknowledgements

[Claude Code](https://claude.com/claude-code) is used as an assistant for this project.
Beyond searching Mathlib for existing results, carrying out mechanical refactorings
(renamings, moving material to its proper file, following the Mathlib naming conventions)
and keeping the documentation in step with the Lean code, Claude also takes part in the
mathematics: finding the right form for statements, proposing the mathematical proof of
intermediate steps, and spotting where an argument can be simplified or made more general.

This project relies on [Mathlib](https://github.com/leanprover-community/mathlib4), the
Lean community's mathematical library.
