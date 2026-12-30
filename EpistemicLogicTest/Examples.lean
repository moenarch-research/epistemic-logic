/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import EpistemicLogic

/-! Worked examples. -/

namespace EpistemicLogicTest

open ModalLogic EpistemicLogic

/-- An agent who cannot tell the two worlds apart withholds judgement on which is actual. -/
example : Withholds ⟨fun _ _ => True⟩ (· = true) false :=
  ⟨fun h => Bool.noConfusion (h false trivial), fun h => h true trivial rfl⟩

/-- For a relational model with factive knowledge, unrestricted knowability at a world makes every
truth there known. -/
example {World : Type} {E R : Frame World} (hE : E.Reflexive) {w : World}
    (h : ∀ Q, Q w → (Fitch.relational E R).Knowable Q w) {P : World → Prop} (hP : P w) :
    Knows E P w :=
  Fitch.Model.knows_of_knowability (Fitch.laws_relational hE R) h hP

open Justification in
/-- From evidence for `A → B` and for `A`, application gives evidence for `B`. -/
example {A B : Formula Unit Empty Bool} :
    Proves (fun c C => C = if c then .imp A B else A) (.ev (.app (.const true) (.const false)) B) :=
  .mp (.mp (.app _ _ A B) (.const rfl)) (.const rfl)

end EpistemicLogicTest
