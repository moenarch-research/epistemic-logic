/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import EpistemicLogic.Knowledge
public import ModalLogic.Cube

/-!
# Belief and Moore's paradox

Belief is represented like knowledge, by a frame of doxastic alternatives, but a world need not be
among its own alternatives, so beliefs may be false. The usual conditions are those of `KD45`:
serial, transitive and Euclidean.

## Main statements

* `Believes.not_believes_not`, `Believes.believes_believes`, `believes_not_believes`: consistency
  and the two introspection laws.
* `forall_believes_imp_iff`: beliefs at `w` are all true exactly when `w` is an alternative to
  itself.
* `not_believes_omissive`, `not_believes_commissive`: Moore's paradox. "`P`, but I do not
  believe `P`" and "`P`, but I believe not `P`" can be true, but cannot be believed.
-/

@[expose] public section

universe u

namespace EpistemicLogic

open ModalLogic

variable {World : Type u}

/-- `Believes B P w`: at `w`, `P` holds in every doxastic alternative given by `B`. -/
def Believes (B : Frame World) (P : World → Prop) (w : World) : Prop :=
  B.Box P w

/-- The agent believes neither `P` nor its negation. -/
def Withholds (B : Frame World) (P : World → Prop) (w : World) : Prop :=
  ¬ Believes B P w ∧ ¬ Believes B (fun v => ¬ P v) w

variable {B E : Frame World} {P Q : World → Prop} {w : World}

namespace Believes

/-- Belief is closed under consequences: whoever believes `P` believes whatever `P` implies at every
world. -/
theorem mono (h : Believes B P w) (hPQ : ∀ v, P v → Q v) : Believes B Q w :=
  Frame.Box.mono h hPQ

/-- Closure under believed implication. -/
theorem mp (h : Believes B (fun v => P v → Q v) w) (hP : Believes B P w) : Believes B Q w :=
  Frame.Box.mp h hP

/-- A conjunction is believed if and only if both parts are. -/
theorem and_iff : Believes B (fun v => P v ∧ Q v) w ↔ Believes B P w ∧ Believes B Q w :=
  Frame.box_and_iff

/-- Consistency of belief. -/
theorem not_believes_not (h : Believes B P w) (hB : B.Serial) :
    ¬ Believes B (fun v => ¬ P v) w :=
  hB.not_box_not h

/-- Positive introspection. -/
theorem believes_believes (h : Believes B P w) (hB : B.Transitive) :
    Believes B (Believes B P) w :=
  hB.box_box h

end Believes

/-- Negative introspection. -/
theorem believes_not_believes (h : ¬ Believes B P w) (hB : B.Euclidean) :
    Believes B (fun v => ¬ Believes B P v) w :=
  hB.box_not_box h

/-- All beliefs held at `w` are true if and only if `w` is a doxastic alternative to itself. -/
theorem forall_believes_imp_iff : (∀ P, Believes B P w → P w) ↔ B.access w w :=
  ⟨fun h => h (B.access w) fun _ hv => hv, fun h _ hP => hP w h⟩

/-- What is known is believed, if every doxastic alternative is an epistemic alternative. -/
theorem Knows.believes (h : Knows E P w) (hBE : ∀ v, B.access w v → E.access w v) :
    Believes B P w :=
  fun v hwv => h v (hBE v hwv)

/-! ### Agents with the same alternatives everywhere -/

/-- The frame in which every world has the same alternatives, those satisfying `core`. -/
def constantFrame (core : World → Prop) : Frame World :=
  ⟨fun _ v => core v⟩

/-- If the set of doxastic alternatives is the same at every world and not empty, the laws of KD45
hold. -/
theorem kd45_constantFrame {core : World → Prop} (h : ∃ v, core v) :
    System.KD45.Satisfies (constantFrame core) :=
  ⟨fun _ => h, fun _ _ _ _ hu => hu, fun _ _ _ _ hu => hu⟩

/-- `KD45` allows false belief. -/
theorem exists_false_belief :
    ∃ (B : Frame Bool) (P : Bool → Prop) (w : Bool),
      System.KD45.Satisfies B ∧ Believes B P w ∧ ¬ P w :=
  ⟨constantFrame (· = true), (· = true), false, kd45_constantFrame ⟨true, rfl⟩,
    fun _ hv => hv, Bool.false_ne_true⟩

/-! ### Moore's paradox -/

/-- The omissive Moore content: `P`, but the agent does not believe `P`. -/
def Omissive (B : Frame World) (P : World → Prop) (w : World) : Prop :=
  P w ∧ ¬ Believes B P w

/-- The commissive Moore content: `P`, but the agent believes not `P`. -/
def Commissive (B : Frame World) (P : World → Prop) (w : World) : Prop :=
  P w ∧ Believes B (fun v => ¬ P v) w

/-- The omissive content cannot be believed by a consistent agent with positive introspection. -/
theorem not_believes_omissive (hs : B.Serial) (ht : B.Transitive) :
    ¬ Believes B (Omissive B P) w := fun h =>
  let ⟨v, hwv⟩ := hs w
  (h v hwv).2 ((h.mono fun _ => And.left).believes_believes ht v hwv)

/-- The commissive content cannot be believed by a consistent agent with positive introspection. -/
theorem not_believes_commissive (hs : B.Serial) (ht : B.Transitive) :
    ¬ Believes B (Commissive B P) w := fun h =>
  let ⟨v, hwv⟩ := hs w
  let ⟨u, hvu⟩ := hs v
  (h v hwv).2 u hvu (h u (ht w v u hwv hvu)).1

/-- Both Moore contents can nevertheless be true of a `KD45` agent. -/
theorem exists_omissive_and_commissive :
    ∃ (B : Frame Bool) (P : Bool → Prop) (w : Bool),
      System.KD45.Satisfies B ∧ Omissive B P w ∧ Commissive B P w :=
  ⟨constantFrame (· = true), (· = false), false, kd45_constantFrame ⟨true, rfl⟩,
    ⟨rfl, fun h => Bool.noConfusion (h true rfl)⟩,
    ⟨rfl, fun _ hv hn => Bool.noConfusion (hv.symm.trans hn)⟩⟩

end EpistemicLogic
