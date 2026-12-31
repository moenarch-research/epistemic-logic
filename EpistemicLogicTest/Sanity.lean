/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import EpistemicLogic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common

/-! Each definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together and are needed. -/

namespace EpistemicLogicTest.Sanity

open ModalLogic EpistemicLogic

/-! ### Knowledge and belief -/

/-- Worlds `false` and `true`; only `true` is an alternative, from everywhere. -/
abbrev optimist : Frame Bool := constantFrame (· = true)

/-- At `false` the agent believes something false, and at `true` the same belief is true. -/
example : Believes optimist (· = true) false ∧ Believes optimist (· = true) true ∧
    ¬ Believes optimist (· = false) false :=
  ⟨fun _ h => h, fun _ h => h, fun h => Bool.noConfusion (h true rfl)⟩

/-- An agent with a constant frame believes the consequences of its core, at every world. -/
example {World : Type} (core P : World → Prop) (w : World) :
    Believes (constantFrame core) P w ↔ ∀ v, core v → P v := Iff.rfl

/-- With an empty core the agent believes everything, so `kd45_constantFrame` needs a world in the
core. -/
example : (∀ P w, Believes (constantFrame fun _ : Bool => False) P w) ∧
    ¬ System.KD45.Satisfies (constantFrame fun _ : Bool => False) :=
  ⟨fun _ _ _ h => h.elim, fun h => (h.1 true).elim fun _ h => h⟩

/-- Withholding judgement is different from believing the negation, and from believing. -/
example : Withholds (constantFrame fun _ : Bool => True) (· = true) true ∧
    ¬ Withholds optimist (· = true) true ∧ ¬ Withholds optimist (· = false) true :=
  ⟨⟨fun h => Bool.noConfusion (h false trivial), fun h => h true trivial rfl⟩,
    fun h => h.1 fun _ h => h, fun h => h.2 fun _ hv hn => Bool.noConfusion (hv.symm.trans hn)⟩

/-- The two Moore contents are different: an agent without an opinion makes only the omissive one
true. -/
example : let B := constantFrame fun _ : Bool => True
    Omissive B (· = true) true ∧ ¬ Commissive B (· = true) true ∧ ¬ Omissive B (· = true) false :=
  ⟨⟨rfl, fun h => Bool.noConfusion (h false trivial)⟩, fun h => h.2 true trivial rfl,
    fun h => Bool.noConfusion h.1⟩

/-- An agent without alternatives believes the omissive content, and an agent who believes to be
wrong about `P` without noticing it believes both. So neither frame condition can be dropped. -/
example : Believes (constantFrame fun _ : Bool => False)
      (Omissive (constantFrame fun _ => False) (· = true)) true ∧
    let B : Frame Bool := ⟨fun w v => w ≠ v⟩
    B.Serial ∧ Believes B (Omissive B (· = true)) false ∧
      Believes B (Commissive B (· = true)) false := by
  refine ⟨fun _ h => h.elim, fun w => ⟨!w, by cases w <;> decide⟩, ?_, ?_⟩ <;>
    rintro (_ | _) h
  · exact (h rfl).elim
  · exact ⟨rfl, fun h => Bool.noConfusion (h false (by decide))⟩
  · exact (h rfl).elim
  · exact ⟨rfl, fun u hu ht => hu ht.symm⟩

/-! ### Fitch's paradox -/

section Fitch

open Fitch

/-- Everything is known at the world `true`, and nothing at `false`. Conjunctions are respected and
factivity fails. -/
def dogmatist : Fitch.Model Bool := ⟨⟨fun _ _ => True⟩, fun _ w => w = true⟩

/-- Without factivity the paradox disappears: every truth is knowable, and some truth is unknown. -/
example : (∀ (P Q : Bool → Prop) w, dogmatist.knows (fun v => P v ∧ Q v) w → dogmatist.knows P w) ∧
    ¬ dogmatist.Laws ∧ (∀ Q w, dogmatist.Knowable Q w) ∧ dogmatist.Unknown (· = false) false :=
  ⟨fun _ _ _ h => h, fun h => Bool.noConfusion (h.factive (· = false) true rfl),
    fun _ _ => ⟨true, trivial, rfl⟩, rfl, Bool.false_ne_true⟩

/-- At `false` only what is false at `true` is known. Knowledge is factive, but a conjunction can
be known without its first conjunct. -/
def narrow : Fitch.Model Bool :=
  ⟨⟨fun _ _ => True⟩, fun P w => P w ∧ (w = true ∨ ¬ P true)⟩

/-- Without knowledge of conjuncts the paradox disappears as well. -/
example : (∀ P w, narrow.knows P w → P w) ∧ ¬ narrow.Laws ∧
    (∀ Q w, Q w → narrow.Knowable Q w) ∧ narrow.Unknown (fun _ => True) false := by
  refine ⟨fun _ _ h => h.1, fun h => ?_, fun Q w hQ => ?_, trivial, ?_⟩
  · have := (h.and_left (fun _ => True) (· = false) false ⟨⟨trivial, rfl⟩, .inr (by simp)⟩).2
    simp at this
  · by_cases ht : Q true
    · exact ⟨true, trivial, ht, .inl rfl⟩
    · exact ⟨w, trivial, hQ, .inr ht⟩
  · rintro ⟨-, h⟩
    simp at h

/-- Knowability looks at possible worlds, not at alternatives: `P` can be known, but not here, and
where no other world is possible it cannot be known. -/
example : let E : Frame Bool := ⟨fun w v => w = false ∨ w = v⟩
    ¬ (relational E ⟨(· = ·)⟩).Knowable (· = true) false ∧
      (relational E ⟨fun _ _ => True⟩).Knowable (· = true) false :=
  ⟨fun ⟨_, h, hk⟩ => Bool.noConfusion (hk false (.inl h.symm)),
    true, trivial, fun _ h => (h.resolve_left (by decide)).symm⟩

/-- A relational model with factive knowledge in which all truths are knowable: the paradox has a
model, in which all truths are known. -/
example : let M := relational (World := Bool) ⟨(· = ·)⟩ ⟨(· = ·)⟩
    M.Laws ∧ (∀ Q w, Q w → M.Knowable Q w) ∧ ∀ Q w, Q w → M.knows Q w :=
  ⟨laws_relational (fun _ => rfl) _, fun _ w h => ⟨w, rfl, fun _ e => e ▸ h⟩,
    fun _ _ h _ e => e ▸ h⟩

/-- `laws_relational` needs a reflexive frame. -/
example : ¬ (relational optimist ⟨(· = ·)⟩).Laws :=
  fun h => Bool.false_ne_true (h.factive (· = true) false fun _ h => h)

/-- The first coordinate depends on itself, its negation too, and the second does not. -/
example : DependsOn (World := Bool × Bool) (·.1 = true) (¬ ·.1 = true) ∧
    ¬ DependsOn (World := Bool × Bool) (·.1 = true) (·.2 = true) :=
  ⟨fun _ _ h => not_congr h, fun h => by simpa using h (true, true) (true, false) Iff.rfl⟩

/-- Dependence as definability: `Q` depends only on `P` exactly if `Q` is a function of the truth
value of `P`. -/
example {World : Type} (P Q : World → Prop) :
    DependsOn P Q ↔ ∃ f : Prop → Prop, ∀ w, Q w ↔ f (P w) := by
  constructor
  · intro h
    refine ⟨fun p => ∃ u, (P u ↔ p) ∧ Q u, fun w => ⟨fun hw => ⟨w, Iff.rfl, hw⟩, ?_⟩⟩
    rintro ⟨u, hu, hQ⟩
    exact (h u w hu).mp hQ
  · rintro ⟨f, hf⟩ u v h
    rw [hf, hf, propext h]

end Fitch

/-! ### Justification logic: truth -/

open Justification

section Forgetful

variable {World Atom Var Const : Type}

/-- The forgetful projection to modal logic: `t : A` becomes `□A`. -/
def forget : Justification.Formula Atom Var Const → ModalLogic.Formula Atom
  | .atom p => .atom p
  | .falsum => .falsum
  | .imp A B => .imp (forget A) (forget B)
  | .ev _ A => .box (forget A)

/-- If every term is evidence for everything, `t : A` says that `A` holds at all alternatives, and
truth is truth of the modal projection. -/
example (F : Frame World) (V : World → Atom → Prop) (A : Justification.Formula Atom Var Const)
    (w : World) : Sat ⟨F, V, fun _ _ _ => True⟩ w A ↔ Holds F V w (forget A) := by
  induction A generalizing w with
  | atom => exact Iff.rfl
  | falsum => exact Iff.rfl
  | imp A B ihA ihB => exact imp_congr (ihA w) (ihB w)
  | ev t A ih =>
    exact ⟨fun h v hv => (ih v).mp (h.2 v hv),
      fun h => ⟨trivial, fun v hv => (ih v).mpr (h v hv)⟩⟩

/-- In every model an evidence statement implies the necessity of what it is evidence for. -/
example (M : Justification.Model World Atom Var Const) (t : Term Var Const)
    (A : Justification.Formula Atom Var Const) (w : World) (h : Sat M w (.ev t A)) :
    M.frame.Box (fun v => Sat M v A) w := h.2

end Forgetful

/-- Formulas and terms with one atom, the variables `x`, `y` and one constant. -/
abbrev Fml := Justification.Formula Unit Bool Unit
/-- Terms with the variables `x`, `y` and one constant. -/
abbrev Tm := Term Bool Unit

/-- The atom. -/
abbrev p : Fml := .atom ()
/-- The first variable. -/
abbrev x : Tm := .var true
/-- The second variable. -/
abbrev y : Tm := .var false
/-- The constant. -/
abbrev c : Tm := .const ()

/-- One reflexive world where `p` is true, with evidence generated from a base. -/
abbrev point (base : Tm → Fml → Prop) : Justification.Model Unit Unit Bool Unit :=
  generatedModel ⟨fun _ _ => True⟩ (fun _ _ => True) fun _ => base

/-- The base in which `x` is evidence for `p`, and nothing else is evidence for anything. -/
def onlyX (t : Tm) (A : Fml) : Prop := t = x ∧ A = p

/-- Evidence and truth are independent: `p` is true, `x` is evidence for it and `y` is not. And
where `p` is false at an alternative, `x : p` is false although `x` is admissible. -/
example : Sat (point onlyX) () (.ev x p) ∧ Sat (point onlyX) () p ∧
    ¬ Sat (point onlyX) () (.ev y p) ∧
    ¬ Sat (generatedModel ⟨fun _ _ => True⟩ (fun _ _ => False) fun _ : Unit => onlyX) ()
      (.ev x p) := by
  refine ⟨⟨.base ⟨rfl, rfl⟩, fun _ _ => trivial⟩, trivial, ?_, fun h => h.2 () trivial⟩
  rintro ⟨⟨⟨⟩, _⟩, _⟩

/-- `x : p` can be true where `p` is false, on a frame that is not reflexive. -/
example : let M : Justification.Model Bool Unit Bool Unit :=
      ⟨optimist, fun w _ => w = true, fun _ _ _ => True⟩
    Sat M false (.ev x p) ∧ ¬ Sat M false p :=
  ⟨⟨trivial, fun _ h => h⟩, Bool.false_ne_true⟩

/-! ### Justification logic: the closure conditions -/

/-- The model over one world in which exactly the pairs in `E` are admissible. -/
abbrev raw (E : Tm → Fml → Prop) : Justification.Model Unit Unit Bool Unit :=
  ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ => E⟩

/-- The base in which `x` is evidence for `p → p` and `y` for `p`. -/
def pair (t : Tm) (A : Fml) : Prop := t = x ∧ A = .imp p p ∨ t = y ∧ A = p

/-- Taken as it is, this evidence is not closed under application or sum. What it generates is. -/
example : ¬ (raw pair).AppClosed ∧ ¬ (raw pair).SumClosed ∧
    (point pair).AppClosed ∧ (point pair).SumClosed := by
  have h : (point pair).IsClosed fun _ _ => False :=
    isClosed_generatedModel _ _ fun _ _ _ h => h.elim
  refine ⟨fun h => ?_, fun h => ?_, h.app, h.sum⟩
  · simpa [pair] using h () x y p p (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
  · simpa [pair] using h () y x p (.inl (.inr ⟨rfl, rfl⟩))

/-- Closure under sum asks for both summands: with evidence that only looks at the left summand it
fails. -/
def leftmost : Tm → Tm
  | .sum s _ => leftmost s
  | t => t

example : (∀ s t A, (leftmost s = x ∧ A = p) → leftmost (.sum s t) = x ∧ A = p) ∧
    ¬ (raw fun t A => leftmost t = x ∧ A = p).SumClosed :=
  ⟨fun _ _ _ h => h, fun h => by simpa [leftmost] using h () y x p (.inr ⟨rfl, rfl⟩)⟩

/-- The two closure conditions are independent of each other. -/
example : (∃ M : Justification.Model Unit Unit Bool Unit, M.AppClosed ∧ ¬ M.SumClosed) ∧
    ∃ M : Justification.Model Unit Unit Bool Unit, M.SumClosed ∧ ¬ M.AppClosed := by
  refine ⟨⟨raw onlyX, ?_, ?_⟩, raw fun _ A => A = p ∨ A = .imp p .falsum, ?_, ?_⟩
  · rintro _ s t A B ⟨_, h⟩ _
    cases h
  · exact fun h => by simpa [onlyX] using h () x x p (.inl ⟨rfl, rfl⟩)
  · exact fun _ _ _ _ h => h.elim id id
  · exact fun h => by simpa using h () x x p .falsum (.inr rfl) (.inl rfl)

/-- The specification in which the constant is evidence for `A`. -/
abbrev spec (A : Fml) : ConstSpec Unit Bool Unit := fun _ B => B = A

/-- Respecting a specification is about evidence, and validating it is about truth. Neither implies
the other. -/
example : (raw fun t _ => t = c).Respects (spec .falsum) ∧
    ¬ (raw fun t _ => t = c).Validates (spec .falsum) ∧
    (raw fun _ _ => False).Validates (spec p) ∧ ¬ (raw fun _ _ => False).Respects (spec p) :=
  ⟨fun _ _ _ _ => rfl, fun h => h () _ rfl (), fun _ _ h _ => h ▸ trivial,
    fun h => h () () p rfl⟩

/-- `Validates` speaks about all worlds: a formula true at one world is not enough. -/
example : ¬ (⟨⟨fun _ _ => False⟩, fun w _ => w = true, fun _ _ _ => True⟩ :
    Justification.Model Bool Unit Bool Unit).Validates (spec p) :=
  fun h => Bool.false_ne_true (h () p rfl false)

/-- `IsClosed` has all three parts: evidence generated from an empty base is closed under both
operations but does not respect a specification. -/
example : (point fun _ _ => False).IsClosed (fun _ _ => False) ∧
    ¬ (point fun _ _ => False).IsClosed (spec p) ∧
    (point fun t A => t = c ∧ A = p).IsClosed (spec p) :=
  ⟨isClosed_generatedModel _ _ fun _ _ _ h => h.elim,
    fun h => by cases h.const () () p rfl; assumption,
    isClosed_generatedModel _ _ fun _ _ _ h => ⟨rfl, h⟩⟩

/-- Two worlds, `false` sees `true` and nothing else is seen. Evidence that is only there at `true`
persists, and evidence that is only there at `false` gets lost. -/
example : let M (b : Bool) : Justification.Model Bool Unit Bool Unit :=
      ⟨⟨fun w v => w = false ∧ v = true⟩, fun _ _ => True, fun w _ _ => w = b⟩
    (M true).Monotone ∧ ¬ (M false).Monotone :=
  ⟨fun _ _ _ _ h _ => h.2, fun h => Bool.noConfusion (h false true x p ⟨rfl, rfl⟩ rfl)⟩

/-! ### Proof checkers -/

/-- The specification in which the constant is evidence for every formula `A → t : A`. -/
def checker : ConstSpec Unit Bool Unit := fun _ B => ∃ t A, B = .imp A (.ev t A)

/-- The base with this constant and with `x` as evidence for `p`. -/
def checkBase (t : Tm) (A : Fml) : Prop := onlyX t A ∨ t = c ∧ checker () A

/-- With closure under application, applying this constant to a term checks it. The term itself is
no check: `x` is evidence for `p` but not for `x : p`. -/
theorem checks : (point checkBase).Checks (.app c) ∧ ¬ (point checkBase).Checks id := by
  refine ⟨fun _ t A h => .app (.base (.inr ⟨rfl, t, A, rfl⟩)) h, fun h => ?_⟩
  have h := h () x p (.base (.inl ⟨rfl, rfl⟩))
  cases h with
  | base h => simp [checkBase, onlyX] at h

/-- All hypotheses of positive introspection hold in this model. -/
example : Sat (point checkBase) () (.ev (.app c x) (.ev x p)) :=
  sat_ev_ev ⟨.base (.inl ⟨rfl, rfl⟩), fun _ _ => trivial⟩ (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) checks.1

/-- Persistence is needed for it: here `x : p` is true at `false`, the checker works, the frame is
transitive, and `c·x : (x : p)` is false. -/
example : let M : Justification.Model Bool Unit Bool Unit :=
      ⟨⟨fun w v => w = false ∧ v = true⟩, fun _ _ => True, fun w _ _ => w = false⟩
    Sat M false (.ev x p) ∧ M.frame.Transitive ∧ M.Checks (.app c) ∧
      ¬ Sat M false (.ev (.app c x) (.ev x p)) :=
  ⟨⟨rfl, fun _ _ => trivial⟩, fun _ _ _ h h' => ⟨h.1, h'.2⟩, fun _ _ _ h => h,
    fun h => Bool.noConfusion (h.2 true ⟨rfl, rfl⟩).1⟩

/-! ### Subterms and generated evidence -/

/-- The list of subterms of a term. -/
def subterms : Tm → List Tm
  | .var v => [.var v]
  | .const d => [.const d]
  | .app s t => .app s t :: (subterms s ++ subterms t)
  | .sum s t => .sum s t :: (subterms s ++ subterms t)

/-- `Occurs` is membership in the list of subterms. -/
example (u t : Tm) : Occurs u t ↔ u ∈ subterms t := by
  constructor
  · intro h
    induction h with
    | refl => cases u <;> simp [subterms]
    | _ => simp [subterms, *]
  · induction t with
    | var v => simp only [subterms, List.mem_singleton]; rintro rfl; exact .refl _
    | const d => simp only [subterms, List.mem_singleton]; rintro rfl; exact .refl _
    | app s t ihs iht =>
      simp only [subterms, List.mem_cons, List.mem_append]
      rintro (rfl | h | h)
      exacts [.refl _, .appLeft _ (ihs h), .appRight _ (iht h)]
    | sum s t ihs iht =>
      simp only [subterms, List.mem_cons, List.mem_append]
      rintro (rfl | h | h)
      exacts [.refl _, .sumLeft _ (ihs h), .sumRight _ (iht h)]

/-- `x` and `y` occur in `x·(c + y)`, and `x·y` does not. -/
example : Occurs x (.app x (.sum c y)) ∧ Occurs y (.app x (.sum c y)) ∧
    ¬ Occurs (.app x y) (.app x (.sum c y)) := by
  refine ⟨.appLeft _ (.refl _), .appRight _ (.sumRight _ (.refl _)), ?_⟩
  intro h
  cases h with
  | appLeft _ h => cases h
  | appRight _ h => cases h with
    | sumLeft _ h => cases h
    | sumRight _ h => cases h

/-- Application is directed: from `x : p → p` and `y : p` one gets `x·y : p`, but `y·x` is evidence
for nothing. -/
example : Generated pair (.app x y) p ∧ ∀ A, ¬ Generated pair (.app y x) A := by
  refine ⟨.app (.base (.inl ⟨rfl, rfl⟩)) (.base (.inr ⟨rfl, rfl⟩)), fun A h => ?_⟩
  cases h with
  | base h => simp [pair] at h
  | app h _ => cases h with | base h => simp [pair] at h

/-- A sum collects what both summands are evidence for, and a base term keeps only its own. -/
example (A : Fml) : (Generated pair (.sum x y) A ↔ A = .imp p p ∨ A = p) ∧
    (Generated pair x A ↔ A = .imp p p) := by
  have hx : Generated pair x A ↔ A = .imp p p :=
    ⟨fun h => by cases h with | base h => simpa [pair] using h, fun h => .base (.inl ⟨rfl, h⟩)⟩
  refine ⟨⟨fun h => ?_, ?_⟩, hx⟩
  · cases h with
    | base h => simp [pair] at h
    | sumLeft _ h => exact .inl (hx.mp h)
    | sumRight _ h => cases h with | base h => exact .inr (by simpa [pair] using h)
  · rintro (h | h)
    exacts [.sumLeft _ (hx.mpr h), .sumRight _ (.base (.inr ⟨rfl, h⟩))]

/-- Generated evidence is the intersection of all closed evidence that contains the base. -/
example (base : Tm → Fml → Prop) (t : Tm) (A : Fml) :
    Generated base t A ↔ ∀ M : Justification.Model Unit Unit Bool Unit,
      M.AppClosed → M.SumClosed → (∀ t A, base t A → M.admits () t A) → M.admits () t A := by
  refine ⟨fun h M happ hsum hb => h.admits happ hsum hb, fun h => ?_⟩
  have hc : (point base).IsClosed fun _ _ => False :=
    isClosed_generatedModel _ _ fun _ _ _ h => h.elim
  exact h (point base) hc.app hc.sum fun _ _ => .base

/-- In the generated model the evidence can differ from world to world. -/
example :
    let M : Justification.Model Bool Unit Bool Unit :=
      generatedModel ⟨fun _ _ => False⟩ (fun _ _ => True) fun w t A => w = true ∧ onlyX t A
    Sat M true (.ev (.sum y x) p) ∧ ¬ Sat M false (.ev (.sum y x) p) :=
  ⟨⟨.sumRight _ (.base ⟨rfl, rfl, rfl⟩), fun _ h => h.elim⟩, fun h =>
    let ⟨_, _, h, _⟩ := Generated.exists_occurs h.1; Bool.false_ne_true h.1⟩

/-! ### Derivability -/

/-- `A → A` is derivable, and so is `x : p → (x + y) : p`. -/
example (cs : ConstSpec Unit Bool Unit) (A : Fml) :
    Proves cs (.imp A A) ∧ Proves cs (.imp (.ev x p) (.ev (.sum x y) p)) :=
  ⟨.mp (.mp (.s A (.imp A A) A) (.k _ _)) (.k _ _), .sumLeft _ _ _⟩

/-- Without specified constants no evidence statement is derivable, not even for `p → p`. -/
theorem not_proves_ev (t : Tm) (A : Fml) : ¬ Proves (fun _ _ => False) (.ev t A) := fun h =>
  let ⟨_, _, h, _⟩ := (h.sound (M := point fun _ _ => False)
    (isClosed_generatedModel _ _ fun _ _ _ h => h.elim) (fun _ _ h => h.elim) ()).1.exists_occurs
  h

/-- With a specification that is false in the model, `const` derives something false there. So
soundness needs `Validates`. -/
example : (point fun t _ => t = c).IsClosed (spec .falsum) ∧
    Proves (spec .falsum) (.ev c .falsum) ∧ ¬ Sat (point fun t _ => t = c) () (.ev c .falsum) :=
  ⟨isClosed_generatedModel _ _ fun _ _ _ _ => rfl, .const rfl, fun h => h.2 () trivial⟩

/-- The hypotheses of soundness hold together: the constant is evidence for `p`, and `p` is true. -/
example : Sat (point fun t A => t = c ∧ A = p) () (.ev c p) :=
  Proves.sound (cs := spec p) (.const rfl) (isClosed_generatedModel _ _ fun _ _ _ h => ⟨rfl, h⟩)
    (fun _ _ h _ => by subst h; trivial) ()

/-- Evidence is not factive in this system, because the frame need not be reflexive. -/
example : ¬ Proves (fun _ _ => False) (.imp (.ev x p) p) := fun h =>
  h.sound (M := (⟨⟨fun _ _ => False⟩, fun _ _ => False, fun _ _ _ => True⟩ :
      Justification.Model Unit Unit Bool Unit))
    ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    (fun _ _ h => h.elim) () ⟨trivial, fun _ h => h.elim⟩

/-- Neither do different terms prove the same: `(x + y) : p → (y + x) : p` is not derivable. -/
example : ¬ Proves (fun _ _ => False) (.imp (.ev (.sum x y) p) (.ev (.sum y x) p)) := fun h => by
  have h := (h.sound (M := point fun t A => t = .sum x y ∧ A = p)
    (isClosed_generatedModel _ _ fun _ _ _ h => h.elim) (fun _ _ h => h.elim) ()
    ⟨.base ⟨rfl, rfl⟩, fun _ _ => trivial⟩).1
  cases h with
  | base h => simp at h
  | sumLeft _ h => cases h with | base h => simp at h
  | sumRight _ h => cases h with | base h => simp at h

/-- The value of a formula in the Heyting algebra with the three values `0 < 1 < 2`, where the atom
has the value `1` and evidence is ignored. -/
def value : Fml → ℕ
  | .atom _ => 1
  | .falsum => 0
  | .imp A B => if value A ≤ value B then 2 else value B
  | .ev _ A => value A

/-- The base is intuitionistic: Peirce's law is not derivable, although it is true in every
model. -/
example : ¬ Proves (fun _ _ => False) (.imp (.imp (.imp p .falsum) p) p) ∧
    ∀ (M : Justification.Model Unit Unit Bool Unit) w,
      Sat M w (.imp (.imp (.imp p .falsum) p) p) := by
  have le (A : Fml) : value A ≤ 2 := by
    induction A with
    | imp A B _ ihB => simp only [value]; split <;> omega
    | ev _ A ih => exact ih
    | _ => simp [value]
  have key {A : Fml} (h : Proves (fun _ _ => False) A) : value A = 2 := by
    induction h with
    | const h => exact h.elim
    | mp _ _ ih₁ ih₂ =>
      rename_i A B _ _
      have := le B
      simp only [value] at ih₁
      split at ih₁ <;> omega
    | k A B => have := le A; have := le B; simp only [value]; grind
    | s A B C => have := le A; have := le B; have := le C; simp only [value]; grind
    | app s t A B => have := le A; have := le B; simp only [value]; grind
    | _ => simp [value]
  exact ⟨fun h => absurd (key h) (by simp [value]),
    fun M w h => Classical.byContradiction fun hn => hn (h fun hp => (hn hp).elim)⟩

end EpistemicLogicTest.Sanity
