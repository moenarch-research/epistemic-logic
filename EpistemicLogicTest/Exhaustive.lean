/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import EpistemicLogic
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks on all frames with two or three worlds and all propositions about them.
Knowledge and belief are computed from their definitions. -/

namespace EpistemicLogicTest.Exhaustive

open ModalLogic EpistemicLogic

/-- The frame on `Fin n` whose accessibility is given by the bits of a number. -/
def frame (n code : ℕ) : Frame (Fin n) := ⟨fun w v => code.testBit (w.val * n + v.val) = true⟩

/-- The proposition about `Fin n` that is true at the worlds given by the bits of a number. -/
def prop (n code : ℕ) (w : Fin n) : Prop := code.testBit w.val = true

instance (n code : ℕ) : DecidableRel (frame n code).access :=
  fun w v => inferInstanceAs (Decidable (code.testBit (w.val * n + v.val) = true))
instance (n code : ℕ) : DecidablePred (prop n code) :=
  fun w => inferInstanceAs (Decidable (code.testBit w.val = true))

section Decide

variable {n : ℕ} (F E R : Frame (Fin n)) [DecidableRel F.access] [DecidableRel E.access]
  [DecidableRel R.access] (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]

instance : Decidable F.Reflexive := inferInstanceAs (Decidable (∀ w, F.access w w))
instance : Decidable F.Serial := inferInstanceAs (Decidable (∀ w, ∃ v, F.access w v))
instance : Decidable F.Transitive :=
  inferInstanceAs (Decidable (∀ w v u, F.access w v → F.access v u → F.access w u))
instance : Decidable F.Euclidean :=
  inferInstanceAs (Decidable (∀ w v u, F.access w v → F.access w u → F.access v u))
instance : DecidablePred (Knows F P) :=
  fun w => inferInstanceAs (Decidable (∀ v, F.access w v → P v))
instance : DecidablePred (Believes F P) :=
  fun w => inferInstanceAs (Decidable (∀ v, F.access w v → P v))
instance : DecidablePred (Withholds F P) := fun w =>
  inferInstanceAs (Decidable (¬ Believes F P w ∧ ¬ Believes F (fun v => ¬ P v) w))
instance : DecidablePred (Omissive F P) :=
  fun w => inferInstanceAs (Decidable (P w ∧ ¬ Believes F P w))
instance : DecidablePred (Commissive F P) :=
  fun w => inferInstanceAs (Decidable (P w ∧ Believes F (fun v => ¬ P v) w))
instance : DecidablePred ((Fitch.relational E R).Knowable P) :=
  fun w => inferInstanceAs (Decidable (∃ v, R.access w v ∧ Knows E P v))
instance : DecidablePred ((Fitch.relational E R).Unknown P) :=
  fun w => inferInstanceAs (Decidable (P w ∧ ¬ Knows E P w))
instance : Decidable (Fitch.DependsOn P Q) :=
  inferInstanceAs (Decidable (∀ u v, (P u ↔ P v) → (Q u ↔ Q v)))
instance : DecidableRel (constantFrame P).access := fun _ v => inferInstanceAs (Decidable (P v))

end Decide

/-! ### The laws of knowledge and belief -/

/-- Factivity, consistency and the two introspection laws hold for all propositions exactly on the
frames with the condition that the theorems assume. -/
def laws (n c : ℕ) : Bool :=
  let F := frame n c
  decide (∀ p : Fin (2 ^ n), ∀ w, Knows F (prop n p) w → prop n p w) == decide F.Reflexive &&
  decide (∀ p : Fin (2 ^ n), ∀ w,
      Believes F (prop n p) w → ¬ Believes F (fun v => ¬ prop n p v) w) ==
    decide F.Serial &&
  decide (∀ p : Fin (2 ^ n), ∀ w, Knows F (prop n p) w → Knows F (Knows F (prop n p)) w) ==
    decide F.Transitive &&
  decide (∀ p : Fin (2 ^ n), ∀ w,
      ¬ Knows F (prop n p) w → Knows F (fun v => ¬ Knows F (prop n p) v) w) ==
    decide F.Euclidean

example : ((List.range 16).all (laws 2)) = true := by decide +kernel

/- The same for all 512 frames with three worlds. -/
#guard (List.range 512).all (laws 3)

/- At every world, an agent believes, disbelieves or withholds judgement. On serial frames exactly
one of the three is the case. -/
#guard (List.range 512).all fun c => (List.finRange 8).all fun p => (List.finRange 3).all fun w =>
    let F := frame 3 c
    let cases := [decide (Believes F (prop 3 p) w), decide (Believes F (fun v => ¬ prop 3 p v) w),
      decide (Withholds F (prop 3 p) w)].count true
    decide (1 ≤ cases) && (!decide F.Serial || cases == 1)

/-! ### Agents with the same alternatives everywhere -/

/-- The frame with a constant core satisfies the conditions of `KD45` exactly if the core is not
empty, and it is reflexive exactly if the core contains every world. -/
example : ∀ c : Fin 8, (let F := constantFrame (prop 3 c)
    (F.Serial ∧ F.Transitive ∧ F.Euclidean ↔ ∃ v, prop 3 c v) ∧
      (F.Reflexive ↔ ∀ v, prop 3 c v)) := by decide +kernel

/-! ### Moore's paradox -/

/- The omissive content cannot be believed on any of the serial transitive frames with three
worlds, and neither can the commissive one. On serial frames the commissive content implies the
omissive one. -/
#guard (List.range 512).all fun c =>
    let F := frame 3 c
    !decide F.Serial || decide (∀ p : Fin 8, ∀ w,
      (Commissive F (prop 3 p) w → Omissive F (prop 3 p) w) ∧
      (F.Transitive → ¬ Believes F (Omissive F (prop 3 p)) w ∧
        ¬ Believes F (Commissive F (prop 3 p)) w))

/-- The omissive content can be believed on some serial frame, and on some transitive frame. -/
example : ([fun c => decide (frame 2 c).Serial, fun c => decide (frame 2 c).Transitive].map
    fun condition => (List.range 16).any fun c => condition c &&
      decide (∃ p : Fin 4, ∃ w, Believes (frame 2 c) (Omissive (frame 2 c) (prop 2 p)) w)) =
    [true, true] := by decide +kernel

/-! ### Fitch's paradox -/

/-- For all pairs of a frame of knowledge and a frame of possibility on two worlds, with factive
knowledge: if every truth at `w` is knowable, every truth at `w` is known. What is true and unknown
is never knowable. -/
example : ((List.range 16).all fun e => (List.range 16).all fun r =>
    let E := frame 2 e
    let M := Fitch.relational E (frame 2 r)
    !decide E.Reflexive || decide (∀ w,
      ((∀ q : Fin 4, prop 2 q w → M.Knowable (prop 2 q) w) →
        ∀ q : Fin 4, prop 2 q w → Knows E (prop 2 q) w) ∧
      ∀ q : Fin 4, ¬ M.Knowable (M.Unknown (prop 2 q)) w)) = true := by decide +kernel

/-- Without factivity both statements fail somewhere. -/
example : ((List.range 16).any fun e => (List.range 16).any fun r => decide (∃ w,
      (∀ q : Fin 4, prop 2 q w → (Fitch.relational (frame 2 e) (frame 2 r)).Knowable (prop 2 q) w) ∧
      ∃ q : Fin 4, (Fitch.relational (frame 2 e) (frame 2 r)).Unknown (prop 2 q) w ∧
        (Fitch.relational (frame 2 e) (frame 2 r)).Knowable
          ((Fitch.relational (frame 2 e) (frame 2 r)).Unknown (prop 2 q)) w)) = true := by
  decide +kernel

/-- `Q` depends only on `P` exactly if it is `P`, its negation, always true or always false. -/
example : ∀ p : Fin 8, ∀ q : Fin 8, Fitch.DependsOn (prop 3 p) (prop 3 q) ↔
    q = p ∨ q.val = 7 - p.val ∨ q = 7 ∨ q = 0 := by decide +kernel

/-- Restricted knowability on two worlds, for the class of contents that depend on `P`. If truth and
knowability coincide for them everywhere, `P` is known where it is true, provided that possibility
is Euclidean and contains the alternatives. -/
example : ((List.range 16).all fun e => (List.range 16).all fun r =>
    let E := frame 2 e
    let R := frame 2 r
    !(decide R.Euclidean && decide (∀ w v, E.access w v → R.access w v)) ||
      decide (∀ p : Fin 4, (∀ q : Fin 4, Fitch.DependsOn (prop 2 p) (prop 2 q) →
          ∀ w, prop 2 q w ↔ (Fitch.relational E R).Knowable (prop 2 q) w) →
        ∀ w, prop 2 p w → Knows E (prop 2 p) w)) = true := by decide +kernel

/-! ### Justification logic -/

open Justification in
/-- Truth in a finite model whose evidence is given by a function with values in `Bool`. -/
def truth {n : ℕ} (F : Frame (Fin n)) [DecidableRel F.access] (V : Fin n → Bool)
    (E : Fin n → Term Bool Unit → Justification.Formula Unit Bool Unit → Bool) :
    Justification.Formula Unit Bool Unit → Fin n → Bool
  | .atom _, w => V w
  | .falsum, _ => false
  | .imp A B, w => !truth F V E A w || truth F V E B w
  | .ev t A, w => E w t A && decide (∀ v, F.access w v → truth F V E A v = true)

open Justification in
/-- This evaluator computes `Sat`. -/
theorem truth_iff {n : ℕ} (F : Frame (Fin n)) [DecidableRel F.access] (V : Fin n → Bool)
    (E : Fin n → Term Bool Unit → Justification.Formula Unit Bool Unit → Bool)
    (A : Justification.Formula Unit Bool Unit) (w : Fin n) :
    truth F V E A w = true ↔ Sat ⟨F, fun w _ => V w = true, fun w t A => E w t A = true⟩ w A := by
  induction A generalizing w with
  | atom | falsum => simp [truth, Sat]
  | imp A B ihA ihB => simp [truth, Sat, ← ihA, ← ihB, Bool.or_eq_true, imp_iff_not_or]
  | ev t A ih => simp [truth, Sat, ← ih]

open Justification in
/-- Evidence for the search: at the worlds in the set `a`, a term is evidence for everything if `x`
occurs in it, and at the worlds in `b` if `y` does. It is closed under sum and not under
application. -/
def evidence (a b : ℕ) (w : Fin 2) : Term Bool Unit → Justification.Formula Unit Bool Unit → Bool
  | .var v, _ => if v then a.testBit w else b.testBit w
  | .const _, _ => false
  | .app s t, A => evidence a b w s A && evidence a b w t A
  | .sum s t, A => evidence a b w s A || evidence a b w t A

open Justification in
/-- Truth in all models with two worlds and evidence of this kind, on the frames with `cond`. -/
def valid (cond : ℕ → Bool) (A : Justification.Formula Unit Bool Unit) : Bool :=
  (List.range 16).all fun f => !cond f || (List.range 4).all fun val => (List.range 4).all fun a =>
    (List.range 4).all fun b => decide (∀ w, truth (frame 2 f) (val.testBit ·) (evidence a b) A w)

open Justification in
/-- The axioms for application and sum are true in all 1024 models. Factivity needs a reflexive
frame. Not true are: evidence for a sum as evidence for a given summand, agreement of different
terms, evidence for whatever is true, and evidence for an implication without evidence for its
premise. -/
example :
    let p : Justification.Formula Unit Bool Unit := .atom ()
    let q : Justification.Formula Unit Bool Unit := .imp p .falsum
    let x : Term Bool Unit := .var true
    let y : Term Bool Unit := .var false
    let all : ℕ → Bool := fun _ => true
    [valid all (.imp (.ev x (.imp p q)) (.imp (.ev y p) (.ev (.app x y) q))),
      valid all (.imp (.ev x p) (.ev (.sum x y) p)), valid all (.imp (.ev y p) (.ev (.sum x y) p)),
      valid (fun f => decide (frame 2 f).Reflexive) (.imp (.ev x p) p)] =
        [true, true, true, true] ∧
    [valid all (.imp (.ev x p) p), valid all (.imp (.ev (.sum x y) p) (.ev x p)),
      valid all (.imp (.ev x p) (.ev y p)), valid all (.imp p (.ev x p)),
      valid all (.imp (.ev x (.imp p q)) (.ev (.app x y) q))] =
        [false, false, false, false, false] := by decide +kernel

end EpistemicLogicTest.Exhaustive
