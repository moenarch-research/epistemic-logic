/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import EpistemicLogic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# A coin under a cup

A coin has been tossed and lies under a cup. Nobody has looked. It shows heads, say. Then “the coin
shows heads” is true, and nobody knows it. Anybody could find out by lifting the cup.

Now take a slightly longer sentence: “the coin shows heads, *and nobody knows it*”. This is true as
well. Could anybody find it out? Whoever lifts the cup sees that it shows heads, but from then on
somebody knows it, and the sentence is false. It is true, and nobody can ever know it.

**Epistemic logic** studies such sentences. Its basic idea is that to know something means to have
ruled out all alternatives in which it is false. An **epistemic alternative** is a situation that is
compatible with everything one knows.
-/

namespace EpistemicLogicTest.Tour

open ModalLogic EpistemicLogic

inductive Side | heads | tails
  deriving DecidableEq, Fintype

inductive Cup | closed | lifted
  deriving DecidableEq, Fintype

open Side Cup

/-- A situation says how the coin lies and whether the cup has been lifted. -/
abbrev World := Side × Cup

/-!
# To know is to rule out

There are four situations. If the cup is lifted, one sees the coin, and the actual situation is the
only alternative. If it is closed, both sides are alternatives.

```figure
hl (0,0) "heads" "cup lifted"
hc (1.3,0) "heads" "cup closed" .accent
tc (2.9,0) "tails" "cup closed"
tl (4.2,0) "tails" "cup lifted"
hc <-> tc "cannot be told apart"
hc -- hl "possible" .dashed
tc -- tl "possible" .dashed
caption: Alternatives are joined by an arrow; every situation is also an alternative to itself. The
dashed lines show what could happen to the same coin.
```
-/

/-- The epistemic alternatives of `u`: the cup is as in `u`, and if it is lifted, so is the coin. -/
def alternatives : Frame World := ⟨fun u v => u.2 = v.2 ∧ (u.2 = lifted → u.1 = v.1)⟩

/-- `Knows alternatives P w` says that `P` holds in all alternatives to `w`. For our four
situations this can be decided by looking at each. -/
instance (P : World → Prop) [DecidablePred P] :
    DecidablePred (Knows alternatives P) :=
  fun u => inferInstanceAs
    (Decidable (∀ v : World, (u.2 = v.2 ∧ (u.2 = lifted → u.1 = v.1)) → P v))

/-- The proposition that the coin shows heads, as a condition on situations. -/
abbrev showsHeads : World → Prop := fun w => w.1 = heads

/-- With the cup lifted, one knows it. -/
example : Knows alternatives showsHeads (heads, lifted) := by decide

/-- With the cup closed, one does not know it. -/
example : ¬ Knows alternatives showsHeads (heads, closed) := by decide

/-- But one knows that one does not know. -/
example :
    Knows alternatives (fun w => ¬ Knows alternatives showsHeads w)
      (heads, closed) := by decide

/-!
Which laws knowledge obeys depends on the alternatives, as always in modal logic. What is known is
true if every situation is an alternative to itself (`Knows.true`). Whoever knows something knows
that they know it if alternatives of alternatives are alternatives (`Knows.knows_knows`). Our four
situations have both properties. In every such model, the agent also knows all consequences of what
is known. No human does, so this is a logic of ideal knowers.

# A truth that nobody can know

Whether something *can* be known is a second question, and it needs a second relation. A situation
is possible from another one if the coin is the same. The cup may be closed or lifted. The model
`Fitch.relational` combines both relations, and `Knowable` means: known in some possible situation.
-/

def sameCoin : Frame World := ⟨fun u v => u.1 = v.1⟩

abbrev coin : Fitch.Model World := Fitch.relational alternatives sameCoin

/-- That the coin shows heads is unknown, but it can be known: lift the cup. -/
example : coin.Knowable showsHeads (heads, closed) :=
  ⟨(heads, lifted), rfl,
    show Knows alternatives showsHeads (heads, lifted) by decide⟩

/-- “It shows heads, and nobody knows it” is true while the cup is closed. -/
example : coin.Unknown showsHeads (heads, closed) :=
  ⟨rfl, show ¬ Knows alternatives showsHeads (heads, closed) by decide⟩

/-- Every situation is an alternative to itself, so knowledge is factive. -/
theorem reflexive : alternatives.Reflexive := fun _ => ⟨rfl, fun _ => rfl⟩

/-- But this cannot be known. -/
example : ¬ coin.Knowable (coin.Unknown showsHeads) (heads, closed) :=
  Fitch.Model.not_knowable_unknown (Fitch.laws_relational reflexive sameCoin)

/-!
# If all truths could be known, all would be known

Some philosophers have held that every truth can be known, at least in principle. The coin shows
what this commits them to. Suppose that some truth `P` is unknown. Then “`P`, and nobody knows
it” is a truth that cannot be known. So if every truth can be known, no truth is unknown. This
is **Fitch's paradox**.

It is a theorem about any notion of knowledge, whether or not it comes from alternatives, under the
two laws in `Fitch.Model.Laws`: what is known is true, and whoever knows “`P` and `Q`” knows `P`.
-/

example {W : Type} {M : Fitch.Model W} (laws : M.Laws) {w : W}
    (h : ∀ Q, Q w → M.Knowable Q w) {P : W → Prop} (hP : P w) : M.knows P w :=
  Fitch.Model.knows_of_knowability laws h hP

/-!
The step from “not unknown” to “known” uses the law of excluded middle. Without it one still gets
`Fitch.Model.not_not_knows_of_knowability`: no truth is unknown.

Can one save the idea by exempting such awkward sentences? Say that only sentences about the coin
itself have to be knowable, not those about who knows what. In our example this works. A
sentence about the coin alone is true exactly where it can be known, and still something is
unknown (`Fitch.exists_unknown_of_restricted_knowability`).

But it works for a special reason. While the cup is closed, “tails” is an alternative that one has
not ruled out, although it is not possible any more: the coin has fallen. Suppose that every
alternative is also possible, and that possibility is Euclidean, as every equivalence relation is.
Then the restriction does not help, whatever class `C` of sentences one chooses:
-/

example {W : Type} {E R : Frame W} (euclidean : R.Euclidean)
    (inside : ∀ w v, E.access w v → R.access w v) {C : (W → Prop) → Prop}
    (h : ∀ Q, C Q → ∀ w, Q w ↔ (Fitch.relational E R).Knowable Q w)
    {P : W → Prop} (hC : C P) {w : W} (hP : P w) : Knows E P w :=
  Fitch.knows_of_restricted_knowability euclidean inside h hC hP

/-!
# “It shows heads, but I do not believe it”

Belief is modelled like knowledge, with one difference: the actual situation need not be among the
alternatives, so beliefs can be false. Then a sentence like the one in the heading can be true.
People disbelieve true things all the time. And yet nobody can believe it about themselves. This
is **Moore's paradox**. The theorem needs two properties of the believer. They have at least one
alternative, so they do not believe contradictions, and they believe that they believe what they
believe.
-/

/-- The sentence can be true, even of an agent with all the usual properties of belief. -/
example : ∃ (B : Frame Bool) (P : Bool → Prop) (w : Bool),
    System.KD45.Satisfies B ∧ Omissive B P w ∧ Commissive B P w :=
  exists_omissive_and_commissive

/-- No consistent believer who knows their own beliefs in this sense can believe it. -/
example {W : Type} {B : Frame W} {P : W → Prop} {w : W} (consistent : B.Serial)
    (introspective : B.Transitive) :
    ¬ Believes B (fun v => P v ∧ ¬ Believes B P v) w :=
  not_believes_omissive consistent introspective

/-!
# How do you know?

So far knowledge had no reasons. **Justification logic** adds them. Instead of “`A` is known” it
says `t : A`, “`t` is evidence for `A`”. Evidence can be combined: if `s` is evidence for `A → B`
and `t` is evidence for `A`, then `s` applied to `t` is evidence for `B`.

Suppose that a friend saw the coin and reports heads, and the rules of a bet say that heads wins.
-/

open Justification

inductive Fact | headsUp | win

inductive Source | report | rules

/-- What each source is evidence for. -/
def shows : ConstSpec Fact Empty Source
  | .report, A => A = .atom .headsUp
  | .rules, A => A = .imp (.atom .headsUp) (.atom .win)

/-- The rules applied to the report are evidence that the bet is won. -/
example : Proves shows (.ev (.app (.const .rules) (.const .report)) (.atom .win)) :=
  .mp (.mp (.app _ _ _ _) (.const rfl)) (.const rfl)

/-!
The evidence term records where the conclusion comes from. The models of this logic are due to
Fitting. There `t : A` is true if `t` is admissible evidence for `A` and `A` holds in all
alternatives. The proof system is sound for the models in which evidence can be combined as
described, and in which the constants are evidence for what the specification says and this is true
(`Proves.sound`).
-/

end EpistemicLogicTest.Tour
