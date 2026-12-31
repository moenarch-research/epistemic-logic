/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Frame

/-!
# Knowledge as truth in all epistemic alternatives

An agent's knowledge is represented by a Kripke frame: `E.access w v` means that `v` is compatible
with everything the agent knows at `w`. The agent knows a proposition at `w` when it holds at
every such `v`.

The agent is idealized. Knowledge in this sense is closed under logical consequence, and whether
it is factive or introspective is a condition on the frame.
-/

@[expose] public section

universe u

namespace EpistemicLogic

open ModalLogic

variable {World : Type u}

/-- `Knows E P w`: at `w`, `P` holds in every epistemic alternative given by `E`. -/
def Knows (E : Frame World) (P : World → Prop) (w : World) : Prop :=
  E.Box P w

variable {E : Frame World} {P Q : World → Prop} {w : World}

namespace Knows

/-- Knowledge is closed under consequences: whoever knows `P` knows whatever `P` implies at every
world. -/
theorem mono (h : Knows E P w) (hPQ : ∀ v, P v → Q v) : Knows E Q w :=
  Frame.Box.mono h hPQ

/-- Closure under known implication. -/
theorem mp (h : Knows E (fun v => P v → Q v) w) (hP : Knows E P w) : Knows E Q w :=
  Frame.Box.mp h hP

/-- A conjunction is known if and only if both parts are. -/
theorem and_iff : Knows E (fun v => P v ∧ Q v) w ↔ Knows E P w ∧ Knows E Q w :=
  Frame.box_and_iff

/-- Knowledge is factive when every world is an alternative to itself. -/
theorem true (h : Knows E P w) (hE : E.Reflexive) : P w :=
  hE.of_box h

/-- Positive introspection: what is known is known to be known. -/
theorem knows_knows (h : Knows E P w) (hE : E.Transitive) : Knows E (Knows E P) w :=
  hE.box_box h

end Knows

/-- Negative introspection: what is not known is known not to be known. -/
theorem knows_not_knows (h : ¬ Knows E P w) (hE : E.Euclidean) :
    Knows E (fun v => ¬ Knows E P v) w :=
  hE.box_not_box h

/-! ### Knowledge that requires justification -/

/-- Suppose that knowing `P` requires being justified, at every world. With positive
introspection, whoever knows `P` then also knows that they are justified. -/
theorem Knows.knows_justified {J : World → Prop} (h : Knows E P w) (hE : E.Transitive)
    (hJ : ∀ v, Knows E P v → J v) : Knows E J w :=
  (h.knows_knows hE).mono hJ

/-- Without positive introspection this fails, even for factive knowledge: an agent can know `P`
and be justified without knowing that they are justified. -/
theorem exists_knows_not_knows_justified :
    ∃ (E : Frame (Fin 3)) (P J : Fin 3 → Prop) (w : Fin 3), E.Reflexive ∧
      (∀ v, Knows E P v → J v) ∧ Knows E P w ∧ ¬ Knows E J w := by
  refine ⟨⟨fun a b => a = b ∨ a.val + 1 = b.val⟩, (· ≠ 2), (· = 0), 0, fun _ => .inl rfl, ?_, ?_,
    fun h => absurd (h 1 (.inr rfl)) (by decide)⟩
  · intro v h
    match v with
    | 0 => rfl
    | 1 => exact absurd rfl (h 2 (.inr rfl))
    | 2 => exact absurd rfl (h 2 (.inl rfl))
  · rintro v (h | h) rfl <;> exact absurd h (by decide)

end EpistemicLogic
