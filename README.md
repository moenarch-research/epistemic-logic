# epistemic-logic

[![CI](https://github.com/moenarch-research/epistemic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/epistemic-logic/actions/workflows/ci.yml)

Epistemic and doxastic logic in Lean 4, on top of [modal-logic](https://github.com/moenarch-research/modal-logic).

**[Tour with examples](https://moenarch-research.github.io/epistemic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/epistemic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`EpistemicLogic.Knowledge`](EpistemicLogic/Knowledge.lean) | knowledge as truth in all epistemic alternatives; factivity and introspection; knowing without knowing that one is justified |
| [`EpistemicLogic.Belief`](EpistemicLogic/Belief.lean) | `KD45` belief, false belief, and Moore’s paradox |
| [`EpistemicLogic.Fitch`](EpistemicLogic/Fitch.lean) | Fitch’s paradox of knowability, constructively and classically, and how far restricting knowability helps |
| [`EpistemicLogic.Justification`](EpistemicLogic/Justification.lean) | justification logic: evidence terms, Fitting models, a Hilbert system and its soundness |

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "EpistemicLogic"
git = "https://github.com/moenarch-research/epistemic-logic"
rev = "v0.2.0"
```

Then `import EpistemicLogic`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Agents are idealised: knowledge and belief are closed under consequence. Justification logic is developed over an intuitionistic base, with soundness but without completeness. There is one agent; common knowledge and dynamic operators are missing.

## Related work

Other Lean 4 projects have the language of knowledge for several agents, which is missing here:

* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): `PaperLib.Logic.Modal.EpistemicKripke` treats S5 models for several agents, with bisimulations and the invariance of epistemic formulas under them. One of its companions, [arXiv 2009.00321](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2009.00321), proves Fitch’s paradox inside a proof system, constructively and classically.
* [linglib](https://github.com/linglib-community/linglib): `Linglib.Logic.Epistemic.Basic` has Hintikka’s language of knowledge and belief for several agents.
* [dynamic-epistemic-logic](https://github.com/moenarch-research/dynamic-epistemic-logic), from this organisation: several agents, common knowledge, announcements and other events.

This library works with propositions as sets of worlds instead of formulas, except for justification logic. Its subject is what can be known or believed at all: Fitch’s paradox with restricted knowability, Moore’s paradox, and evidence terms.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
