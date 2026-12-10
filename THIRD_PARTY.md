# Third-party code

| Package | Source | Revision | License | How it is used |
|---|---|---|---|---|
| sofa-formal | https://github.com/RuifengCao/sofa-formal (R. Cao) | `6abd1d31986fce7dfa7966a142b5ced5a3f5153f` | Apache-2.0 | Lake dependency (`lakefile.toml`); imported, not copied |
| formal-conjectures | https://github.com/google-deepmind/formal-conjectures | `07633450d6b53c2899c797c7a0c20e2d5666beee` | Apache-2.0 | pinned by the specification; used only by `SofaStatement/Bridge*` |

Two files are adapted from formal-conjectures (`FormalConjectures/Wikipedia/MovingSofa.lean`,
commit `07633450`, Apache-2.0), and keep its copyright notice:

| File | Origin | Change |
|---|---|---|
| `SofaStatement/Challenge.lean` | the right-angle definitions | extended to a hallway turning by `θ` |
| `SofaStatement/GerverFormula.lean` | Gerver's formulas | the four constants passed as arguments |

No other code is copied from another source.
