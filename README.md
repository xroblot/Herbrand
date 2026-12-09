# Herbrand

A (mostly) human formalization in Lean 4 / Mathlib of Herbrand's theorem on the class group of `ℚ(ζ_p)`.

Let `p` be an odd prime and `i` an odd integer with `3 ≤ i ≤ p - 2`. If the `ω^i`-component of
the `p`-part of the class group of `ℚ(ζ_p)` is nontrivial, where `ω` is the Teichmüller
character, then `p` divides the numerator of the Bernoulli number `B_{p-i}`.

## Links

* [Blueprint](https://xroblot.github.io/Herbrand/blueprint/)
* [Blueprint as pdf](https://xroblot.github.io/Herbrand/blueprint.pdf)
* [Dependency graph](https://xroblot.github.io/Herbrand/blueprint/dep_graph_document.html)
* [Documentation pages for this repository](https://xroblot.github.io/Herbrand/docs/)

## Status

The project is starting. It builds on Stickelberger's theorem, from the Mathlib pull request
[#46022](https://github.com/leanprover-community/mathlib4/pull/46022): Mathlib is pinned on
that branch until it is merged.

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
