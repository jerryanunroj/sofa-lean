# The Moving Sofa Problem in Angled Hallways, in Lean 4

This repository is a Lean 4 formalization, with Mathlib, of the main theorem of

> Jerry Anunrojwong, *The Moving Sofa Problem in Angled Hallways*,
> [arXiv:2612.17938](https://arxiv.org/abs/2612.17938) (2026).

The paper asks how large a planar shape can turn a corner in a hallway of unit width when the
hallway turns by an angle $0<\theta<\pi$. For every such angle it determines the maximum area
$\mu(\theta)$ among compact connected shapes and identifies every shape that attains it:

- below $\theta_c\approx136.672^\circ$ the optimal sofa belongs to a family that contains
  Gerver's sofa at a right angle;
- above $\theta_c$ it is a convex teardrop that turns against the hallway and comes out back first;
- at $\theta_c$ exactly two shapes are optimal, up to congruence, and at every other angle the
  optimal sofa is unique up to congruence;
- $\mu$ decreases strictly up to $\theta_c$ and increases strictly after it, so $\theta_c$ is the
  unique hardest corner, with $\mu(\theta_c)=1.8674\ldots$.

All of this is proved here, with no unproved assumptions:

```lean
theorem AngledSofa.fullStatement : AngledSofa.FullStatement
```

in `SofaProof/Final.lean`. Its axioms are exactly `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean and Mathlib.

## What you need to trust

Lean's kernel checks the proofs, not that the statement means what the paper says. To trust the
result you need to read the statement, not the proof. The statement is
`SofaStatement/MainTheorem.lean` together with the four files it imports, about 960 lines in all,
which import nothing but Mathlib. `SofaProof/` (947 files) need not be read. The other files of
`SofaStatement/` are tests of the definitions and comparisons with formal-conjectures.

`FullStatement` is the conjunction of `MainTheoremStatement`, `MonotonicityStatement` and
`HardestCornerStatement`, in `SofaStatement/MainTheorem.lean`. Read in this order:

1. `SofaStatement/Challenge.lean`: the hallway turning by `θ` (Definition 1.1.1 of the paper),
   moving sofas and the sofa constant (Definition 1.1.2), and the sofas for acute and right
   angles. The definitions extend the right-angle conventions of
   [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), from which this
   file and `GerverFormula.lean` are adapted.
2. `SofaStatement/ChallengeObtuse.lean`: the teardrop and the three- and five-phase sofas for
   obtuse angles.
3. `SofaStatement/ChallengeUniqueness.lean`: the equality cases.
4. `SofaStatement/GerverFormula.lean`: Gerver's four equations for the right-angle constants.
5. `SofaStatement/MainTheorem.lean`: the statement itself.

The candidate sofas and the angles $\varphi^*$, $\theta_1$, $\theta_2$ and $\theta_c$ are
specified only by their defining equations. The statement itself asserts that these equations
have unique solutions, so no candidate is assumed to exist. Part (e) of the main theorem reads:

```lean
  -- (e) Exact congruence of every maximizer. Both alternatives occur at θc.
  (∀ θ : ℝ, ∀ s : Set ℝ², IsPaperSofa θ s →
    (0 < θ → θ ≤ π / 2 → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ)) ∧
    (π / 2 < θ → θ < θc → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' Gobtuse θ)) ∧
    (θ = θc → (volume s = sofaConstant θ ↔
      (∃ g : E(2), s = g '' Gobtuse θ) ∨ (∃ g : E(2), s = g '' teardrop θ))) ∧
    (θc < θ → θ < π → (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' teardrop θ))) ∧
  (∀ g : E(2), g '' Gobtuse θc ≠ teardrop θc)
```

Comments in `SofaStatement/` cite the paper as "[paper, Definition 10.2.1]" and so on, by its
printed numbers.

The files `SofaStatement/Bridge*.lean` check that at a right angle these definitions agree with
those of formal-conjectures. A few of those comparisons use formal-conjectures' statement about
Gerver's constants, which is proved there with `sorry`. The proof of `fullStatement` never
imports the bridge files, and the audit below checks its axioms directly.

## How to check it

Install [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.33.1`)
and every dependency are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get                     # download the compiled Mathlib
lake build                             # about 50 minutes on 4 cores
python3 check/proof_audit.py --final   # the proof audit
python3 check/axioms.py                # the axiom report for the statement
python3 check/paper_map.py             # every Lean name in PAPER_MAP.md exists
```

`check/proof_audit.py --final` scans every file of `SofaProof/` for `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `@[extern]`, `unsafe` and kernel switches. It then checks
that `AngledSofa.fullStatement` has type exactly `AngledSofa.FullStatement` and that its axioms
are the three standard ones, and prints `STATUS: COMPLETE (standard axioms only)`.
`check/axioms.py` writes its report to `AXIOMS.txt`. A direct check:

```lean
import SofaProof
#check AngledSofa.fullStatement
#print axioms AngledSofa.fullStatement
```

The workflow in `.github/workflows/` runs the same steps on every push.

## The paper map

`PAPER_MAP.md` lists every numbered theorem, proposition, lemma, corollary, definition and remark
of the paper, by its printed number, with the Lean declarations that formalize it. Every numbered
result is formalized as printed. Where the Lean proof departs from the printed argument, the row
says so. One convention applies throughout: the Sobolev curves of Chapters 17 and 18 are
formalized as Lipschitz curves, which include every curve to which those results are applied.

## Dependencies and credits

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [sofa-formal](https://github.com/RuifengCao/sofa-formal) by R. Cao, a Lean proof of Baek's
  theorem that Gerver's sofa is optimal, at commit `6abd1d3` (Apache-2.0). It supplies the
  parameters of Gerver's sofa and infrastructure at the right angle.
- [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), used only by the
  bridge files.

See `THIRD_PARTY.md`. The mathematics builds on J. Baek's proof that Gerver's sofa is optimal
([arXiv:2411.19826](https://arxiv.org/abs/2411.19826)), on the work of J. L. Gerver and D. Romik
on the right-angled problem, on P. Guttesen's construction for acute angles, and on X. He's
numerical study of angled hallways. The penalized selection used for uniqueness follows
[vltanh/lean4-moving-sofa](https://github.com/vltanh/lean4-moving-sofa).

The Lean code was written with the assistance of Claude models (Anthropic). Lean's kernel
checks every proof.

## Citation

Please cite the paper ([arXiv:2612.17938](https://arxiv.org/abs/2612.17938)); `CITATION.cff` has
the same information.

```bibtex
@misc{anunrojwong2026angled,
  author        = {Anunrojwong, Jerry},
  title         = {The Moving Sofa Problem in Angled Hallways},
  year          = {2026},
  eprint        = {2612.17938},
  archivePrefix = {arXiv},
  primaryClass  = {math.MG},
  doi           = {10.48550/arXiv.2612.17938},
  url           = {https://arxiv.org/abs/2612.17938}
}
```

## License

Apache License 2.0; see `LICENSE`.
