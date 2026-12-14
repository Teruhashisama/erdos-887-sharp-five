# Five divisors near the square root

Assuming weak Bombieri–Lang, for every fixed C > 0, all sufficiently large n have at most **five** divisors in the open interval (√n, √n + C·n^(1/4)). The known infinite family with five upper divisors makes the bound sharp.

[Read the proof](PROOF.md). The key step is the equality case of a ramification count: six square fibers would force four poles of the projection, but the two boundary points of the base support at most one pole each.

## Lean check

[Bookkeeping.lean](Lean/Bookkeeping.lean) checks five lemmas: the six-fiber equality conditions, equality of the two boundary orders, the exact order of x, the local bound of one pole, and the final arithmetic contradiction.

The file [compiled on GitHub Actions using Lean 4.19.0](https://github.com/Teruhashisama/erdos-887-sharp-five/actions/runs/49244041347). The axiom checks found no `sorryAx` or custom axioms. With the pinned toolchain, rerun it via:

```sh
lean -DwarningAsError=true Lean/Bookkeeping.lean
```

The geometric inequalities and valuation laws are inputs to these lemmas. This checks their arithmetic consequences, not Riemann–Hurwitz, Siegel, Bombieri–Lang, or the full divisor theorem. The proof was developed with AI assistance.
