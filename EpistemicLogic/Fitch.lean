/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import EpistemicLogic.Knowledge

/-!
# Fitch's paradox of knowability

If every truth can be known, then every truth is known. The argument applies knowability to the
content "`P` is true and not known", which no one can know.

A model has a frame of possible worlds and a knowledge operator. The operator need not come from a
Kripke frame, and the argument needs only two of its laws, stated as `Model.Laws`.

A common reply restricts knowability to a class of contents that does not include the Fitch
content. The second half of this file examines that reply for relational models.

## Main statements

* `Model.not_knowable_unknown`: the content "`P` and not known" is not knowable.
* `Model.not_not_knows_of_knowability`: if every truth at `w` is knowable, no truth at `w` is
  unknown. This is the constructive form; `Model.knows_of_knowability` is the classical one.
* `exists_unknown_of_restricted_knowability`: truth and knowability can coincide for every content
  that depends on a given proposition, at every world, while that proposition is true and unknown.
* `knows_of_restricted_knowability`: they cannot if possibility is Euclidean and every epistemic
  alternative is possible.
-/

@[expose] public section

universe u

namespace EpistemicLogic.Fitch

open ModalLogic

variable {World : Type u}

/-- A frame of possible worlds together with a knowledge operator on world-propositions. -/
structure Model (World : Type u) where
  /-- The worlds possible from a given world. -/
  possible : Frame World
  /-- `knows P w`: at `w`, `P` is known. -/
  knows : (World → Prop) → World → Prop

namespace Model

variable (M : Model World)

/-- `P` is known at some possible world. -/
def Knowable (P : World → Prop) (w : World) : Prop :=
  M.possible.Dia (M.knows P) w

/-- The Fitch content: `P` is true and not known. -/
def Unknown (P : World → Prop) (w : World) : Prop :=
  P w ∧ ¬ M.knows P w

/-- The two laws of knowledge that the argument uses: factivity, and knowledge of the first
conjunct of a known conjunction. -/
structure Laws : Prop where
  factive : ∀ P w, M.knows P w → P w
  and_left : ∀ (P Q : World → Prop) w, M.knows (fun v => P v ∧ Q v) w → M.knows P w

variable {M} {P : World → Prop} {w : World}

/-- No one can know that `P` is true and not known. -/
theorem not_knowable_unknown (hM : M.Laws) : ¬ M.Knowable (M.Unknown P) w :=
  fun ⟨v, _, hv⟩ => (hM.factive _ v hv).2 (hM.and_left _ _ v hv)

/-- **Fitch's paradox**, constructive form. If every truth at `w` is knowable, then no truth at
`w` is unknown. -/
theorem not_not_knows_of_knowability (hM : M.Laws) (h : ∀ Q, Q w → M.Knowable Q w) (hP : P w) :
    ¬ ¬ M.knows P w :=
  fun hn => not_knowable_unknown hM (h _ ⟨hP, hn⟩)

/-- **Fitch's paradox.** If every truth at `w` is knowable, then every truth at `w` is known. -/
theorem knows_of_knowability (hM : M.Laws) (h : ∀ Q, Q w → M.Knowable Q w) (hP : P w) :
    M.knows P w :=
  Classical.byContradiction (not_not_knows_of_knowability hM h hP)

end Model

/-! ### Relational models and restricted knowability -/

/-- The model whose knowledge operator comes from a frame `E` of epistemic alternatives. -/
def relational (E R : Frame World) : Model World :=
  ⟨R, Knows E⟩

/-- The operators of a relational model satisfy the laws that Fitch’s argument needs, if the
relation for knowledge is reflexive. -/
theorem laws_relational {E : Frame World} (hE : E.Reflexive) (R : Frame World) :
    (relational E R).Laws :=
  ⟨fun _ _ h => h.true hE, fun _ _ _ h => h.mono fun _ => And.left⟩

/-- `Q` depends only on `P`: it does not distinguish worlds that agree on `P`. -/
def DependsOn (P Q : World → Prop) : Prop :=
  ∀ u v, (P u ↔ P v) → (Q u ↔ Q v)

/-- Restricted knowability collapses as well if possibility is Euclidean and every epistemic
alternative is possible: when truth and knowability coincide for the contents in a class `C`,
every true content in `C` is known. Knowledge need not be factive for this. -/
theorem knows_of_restricted_knowability {E R : Frame World} (hR : R.Euclidean)
    (hER : ∀ w v, E.access w v → R.access w v) {C : (World → Prop) → Prop}
    (h : ∀ Q, C Q → ∀ w, Q w ↔ (relational E R).Knowable Q w)
    {P : World → Prop} (hC : C P) {w : World} (hP : P w) : Knows E P w := by
  intro u hwu
  obtain ⟨v, hwv, hv⟩ := (h P hC w).mp hP
  exact (h P hC u).mpr ⟨v, hR w u v (hER w u hwu) hwv, hv⟩

/-- Restricted knowability is consistent with ignorance. There are equivalence relations for
knowledge and for possibility, and a proposition `P`, such that every content that depends only
on `P` is true exactly where it is knowable, and yet `P` is somewhere true and not known. -/
theorem exists_unknown_of_restricted_knowability :
    ∃ (E R : Frame (Bool × Bool)) (P : Bool × Bool → Prop) (w : Bool × Bool),
      (E.Reflexive ∧ E.Symmetric ∧ E.Transitive) ∧ (R.Reflexive ∧ R.Symmetric ∧ R.Transitive) ∧
      (∀ Q, DependsOn P Q → ∀ w, Q w ↔ (relational E R).Knowable Q w) ∧
      (relational E R).Unknown P w := by
  -- The first coordinate is the truth value of `P`; it is known exactly where the second is true.
  refine ⟨⟨fun u v => u.2 = v.2 ∧ (u.2 = true → u.1 = v.1)⟩, ⟨fun u v => u.1 = v.1⟩,
    fun u => u.1 = true, (true, false), ⟨fun _ => ⟨rfl, fun _ => rfl⟩, ?_, ?_⟩,
    ⟨fun _ => rfl, fun _ _ => Eq.symm, fun _ _ _ => Eq.trans⟩, ?_, rfl, ?_⟩
  · exact fun u v h => ⟨h.1.symm, fun hv => (h.2 (h.1.trans hv)).symm⟩
  · exact fun u v x h h' => ⟨h.1.trans h'.1, fun hu => (h.2 hu).trans (h'.2 (h.1 ▸ hu))⟩
  · intro Q hQ w
    constructor
    · intro hw
      refine ⟨(w.1, true), rfl, fun v hv => (hQ w v ?_).mp hw⟩
      change w.1 = true ↔ v.1 = true
      rw [← hv.2 rfl]
    · rintro ⟨v, hwv, hv⟩
      refine (hQ w v ?_).mpr (hv v ⟨rfl, fun _ => rfl⟩)
      change w.1 = true ↔ v.1 = true
      rw [hwv]
  · exact fun h => Bool.noConfusion (h (false, false) ⟨rfl, fun h => Bool.noConfusion h⟩)

end EpistemicLogic.Fitch
