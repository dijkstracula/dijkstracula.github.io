---
layout: post.njk
title: "LACI in Lean: How To Design Proofs"
date: 2026-12-31
tags: [post, lean, laci]
series: Notes on `Logic and Computation Interwined` in Lean
series_title: "Verifying LACI's verifiers"
inlineCodeLang: lean4
---

Welcome back and happy new year! Last time we implemented part of Chapter 2 of
Logic and Computation Intertwined, but in Lean.  What we built can be checked
out on Github
[here](https://github.com/dijkstracula/proust-lean/tree/70ca0e7765ef4a9260e8df25b3054295dfe97c82).

We got as far as formalizing the inference rules for the [simply-typed lambda
calculus](https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html) and
wrote type checking and synthesis functions that we _believe_ adhere to those
rules.  In this post we'll prove it!  But what's more, along the way, we'll come
up with a [HtDP](https://htdp.org/2003-09-26/) textbook-style recipe for writing
proofs over data structures that you haven't yet designed yourself.

::: note
If you are confident that we have faithfully translated Racket to Lean in the last
section, feel free to skip all these proof derivations and go straight to the next
part, whenever that gets written.
:::

# Proving our checker and synthesizer correct

OK! Time to prove that our implementations of `typeCheck` and `typeSynth`
behave according to our inference rules.  The goal for this post is to prove
the synthesis function correct, and to set up enough mechanism to you to prove
all of type checking correct on your own if you like.  So

::: margin-note
Note that because these are biconditionals, we'll have to write proofs going
from left to right (where we begin with an assumption of `typeCheck` or
`typeSynth`'s behaviour, concluding with a proof of `Checks` or `Synths`),
and then going from right to left (where we begin with a proof of `Checks` or
`Synths` as a hypothesis, and then prove something about the runtime behaviour
of our program.
:::
```lean4
theorem typeCheck_correct :
  typeCheck Γ e T = .ok () ↔ Checks Γ e T := by sorry

theorem typeSynth_correct :
  typeSynth Γ e = .ok T ↔ Synths Γ e T := by sorry
```

Informally, we can think of these propositions as stating that the type
synthesis implementation faithfully implements the specification (which we
translated from the STLC's inference rules last time).

# A template for proofs of `typeCheck` and `typeSynth`.

Coming from HtDP, this is the straightforward one.  Both `typeCheck` and
`typeSynth` operate over values of type `Expr`; the HtDP recipe for functions
that operate on some datatype requires us pattern-matching on all the possible
constructors of that datatype.  So:

```
theorem expr_tmp (e: Expr) : /- TODO -/ := by
  induction e with
  | Var v => sorry -- TODO
  | App f a IH_f IH_a => sorry -- TODO
  | Lam x b IH_b => sorry -- TODO
  | Ann e t IH_e => sorry -- TODO
```

The `induction` tactic, of course, auto-generates the inductive hypotheses for
us. (From [some older posts](/src/posts/lean-ltl-5), you might recall that it's
the datatype's _recursor_ that makes this possible.)  To make the next section
a bit easier to follow, I'm going to manually write out the recursion and with
a plain old match on `e`.

```
theorem expr_tmp' (e: Expr) : /- TODO-/ :=
  match e with
  | .Var v => sorry -- TODO
  | .App f a =>
      have IH_f := expr_tmp' f
      have IH_a := expr_tmp' a
    sorry
  | .Lam x b =>
      have IH_b := expr_tmp' b
      sorry
  | .Ann e t =>
      have IH_e := expr_tmp' e
      sorry
```

You should convince yourself that these two templates are equivalent for us,
but our rule is going to be this: any time we have a theorem to write with an
`Expr` in our context, we should contemplate using this theorem template as our
scaffolding.

# A template for proofs of `Checks` and `Synths`

We said last time that, since they're inductively-defined propositions, you can
think of `Checks` and `Synths` almost like algebraic datatypes. And since
inductively-defined datatypes have constructors themselves, we can apply the
same "one match arm per constructor" as before!

Just setting up pattern-matching on each of the constructors for `Checks` and
`Synths` gets us a basic template to work from.

```lean4
mutual
  theorem some_check_theorem (h : Checks Γ e T) :=
    match h with
    | .ArrowIntro Hb => sorry -- TODO
    | .Turn Hs       => sorry -- TODO

  theorem some_synth_theorem (h : Synths Γ e T) :=
    match h with
    | .Var Hlookup     => sorry --TODO
    | .ArrowElim Hf Ha => sorry --TODO
    | .Ann He          => sorry --TODO
end
```

Those are the left-hand sides of the pattern matches.  What can we template-out
on the right hand sides?

Remember how last time we used the inference rules to figure out what recursive
calls we needed?  We can do a similar thing to figure out which _inductive
hypotheses_ we might need.

Let's take `ArrowElim`, for type-synthesizng function application, as an
example. The inference rule works like this: to synthesize a type `W` for term
`f a`, we have two things to do: first, _synthesize_ a type `T -> W` for `f`,
then _check_ that `a` has type `T`.  (If that was a mouthful, go back and check
the inference rule.)

Concretely, `some_synth_theorem`, in the `.ArrowElim` match arm, will
correspondingly two pieces of _evidence_ in the proof context: `hf : Synths Γ f
(.Arrow T W)` and `ha : Checks Γ a T`.  How do we get a proof of the right
property of `hf` and `ha`?  By recursing - `some_synth_theorem hf` and
`some_check_theorem ha`!

```lean4
theorem some_synth_theorem (h : Synths Γ e T) : ... :=
  ...
  | .ArrowElim Hf Ha =>
      have IH_hf := some_synth_theorem hf
      have IH_ha := some_check_theorem ha
      sorry
```

Playing the same game with all the match arms in both template theorems, we have:

::: margin-note
Insider baseball for the curious: try to write these theorems using `induction
h` and see what kind of error you get.  The long story short is that the base
`induction` tactic doesn't play well with mutual recursion, and giving the
tactic so-called _motives_ so it can figure it out gets awfully hairy for an
informal blog post. So, we're writing the recursion by hand we can get around
it.
:::
```diff-lean4
mutual
  theorem some_check_theorem (h : Checks Γ e T) :
    /- TODO -/ :=
    match h with
    | .ArrowIntro Hb  =>
+     have IH_hb := some_check_theorem Hb
      sorry
    | .Turn Hs        =>
+     have IH_hs := some_synth_theorem Hs
      sorry

  theorem some_synth_theorem (h : Synths Γ e T) :
    /- TODO -/ :=
    match h with
    | .Var HLookup     => sorry
    | .ArrowElim Hf Ha =>
+     have IH_hf := some_synth_theorem Hf
+     have IH_ha := some_check_theorem Ha
      sorry
    | .Ann He          => 
+     have IH_he := some_check_theorem He
      sorry
end
```

Our rule is going to be like before: any time we are writing a theorem with a
`Checks` or a `Synth` in our context, we should contemplate using this
scaffolding to write the theorem.

# The Completeness proofs

I'm going to start with the completeness proofs first; remember, this direction
of the `iff` says that the implementation will never mis-check or
mis-synthesize a type that the spec requires.

::: margin-note
Of course, writing `h` as an argument is just like making it an antecedent to
an implication.
:::
```lean4
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := sorry

  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := sorry
```

By the rules we set down in the template-design section, we know how to fill
this out: `Checks` and `Synths` will be Props in our context, so we know we'll
want to use the template that operates on those datatypes:

```diff-lean4
mutual
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () :=
+   match h with
+   | .ArrowIntro Hb  =>
+     have IH_hb := check_complete Hb
+     sorry
+   | .Turn Hs        =>
+     have IH_hs := synth_complete Hs
+     sorry

  theorem turn_complete (h: Synths Γ e T) := 
+   have Hs := synth_complete h
+   sorry -- TODO

  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T :=
+   match h with
+   | .Var HLookup    => sorry
+   | .ArrowElim Hf Ha =>
+     have IH_hf := synth_complete Hf
+     have IH_ha := check_complete Ha
+     sorry
+   | .Ann He          => 
+     have IH_he := check_complete He
+     sorry
end
```

This leaves us with five subgoals to prove, one for each arm of the `match` expression:

```lean4
5 Goals

 -- The easy proofs
⊢ typeCheck Γ (Expr.Lam x✝ t✝) (T✝.Arrow W✝) = Except.ok ()
⊢ typeSynth Γ (Expr.Var x✝) = Except.ok T
⊢ typeSynth Γ (e✝.Ann T) = Except.ok T

 -- Trickier...
⊢ typeSynth Γ (f✝.App a✝) = Except.ok T
⊢ typeCheck Γ e T = Except.ok () -- Turn
```

If we can just fill in these five cases, we'll have our completeness proof!

## The easy proofs: `ArrowIntro`, `Var`, and `Ann`

The easy proofs all have a common pattern: we're going to unfold the definition
of `typeSynth` or `typeCheck` to expose its implementation, simplifying the
expression to remove dead code in the function body.  For instance, in the
`ArrowIntro` proof, because the goal explicitly passes an `Arrow` type to `typeCheck`,
`simp` can dead-code-eliminate all other code paths.

Let's do exactly that: `unfold` and `simp` gives us:

```diff-lean4
    ...
    | .ArrowIntro Hb  =>
      have IH_hb := check_complete Hb
+      unfold typeCheck; simp
    -- TODO

1 goal
...
Hb : Checks ((x✝, T✝) :: Γ) t✝ W✝
IH_hb : typeCheck ((x✝, T✝) :: Γ) t✝ W✝ = Except.ok ()
- ⊢ typeCheck Γ (Expr.Lam x✝ t✝) (T✝.Arrow W✝) = Except.ok ()
+ ⊢ typeCheck ((x✝, T✝) :: Γ) t✝ W✝ = Except.ok ()
```

The goal is now _exactly_ what `IH_hb` states!

`Var` and `App` are similarly straightforward: unfold, simplify if necessary,
rewrite from one of our inductive hypotheses, and we're left with a trivial
goal to discharge.

::: margin-note
Technically `simp` knows how to unfold definitions and rewrite equalities
so we could have just written these all as a chained `simp` tactic.  I'll
leave it like this just so it's a bit more explicit, though.
:::
```diff-lean4
mutual
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := by
    match h with
    | .ArrowIntro Hb  =>
      have IH_hb := check_complete Hb
-     sorry
+     unfold typeCheck; simp
+     exact IH_hb
    | .Turn Hs        =>
      have IH_hs := synth_complete Hs
      sorry

  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := by
    match h with
   | .Var HLookup    => 
-     sorry
+     unfold typeSynth; rw [HLookup]
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
      sorry
    | .Ann He          => 
      have IH_he := check_complete He
-     sorry
+     unfold typeSynth; rw [IH_he]; rfl
end
```

### A custom tactic for the common cases

There's a common algorithm in each of these proofs: we unfold the function that
we're currently reasoning about; we rewrite using some equations in the
context; we simplify as necessary; we try to prove that an equality is
definitionally equal.

Let's factor out these proof steps into a _custom tactic_.  After Adam Chlipala's
`crush` tactic, I'm going to call this one `cronch`: the idea is that it's gonna
cronch down our proofs as smartly as possible.  Here's what I've got so far:

```lean4
 -- A goal can be discharged by `cronch f` if we can unfold f, and
 -- then are left with:
 -- 1) A trivial goal;
 -- 2) A goal that can be simplified before cronching
macro "cronch " f:ident : tactic =>
  `(tactic| (
    unfold $f:ident
    repeat' first
      | rfl
      | simp [*]))
```

::: margin-note
One would think that `simp` would automatically try `rfl` as well; not sure why
it wouldn't, but here we are.
:::
This is a macro just like from last time.  It expands to a series of tactic
applications that begins with unfolding the f argument, and then repeatedly trying
to simplify everything in scope, down hopefully to the point where reflexivity can
discharge the proof.  What's cool is this is enough to replace all our proofs so
far with just one `cronch` call!

```diff-lean4
...
    | .ArrowIntro Hb  =>
      have IH_hb := check_complete Hb
+     cronch typeCheck
...
   | .Var HLookup    => 
+     cronch typeSynth
...
    | .Ann He          => 
      have IH_he := check_complete He
+     cronch typeSynth
end
```

## Slightly thornier: cutting through the monadic mechanism

::: margin-note
Did you know that Lean also has a `let mut` mutable binding mechanism too,
that's actually monadic under the hood?
:::
Something that I love about Lean is that, like Haskell, you can very naturally
separate out pure computation from side effects monadically, while making the
syntax look as imperative as possible.  We saw this with `let x <- e`-style
monadic binding instead of ordinary value binding via `let x := e`. 
The language is in general pretty good at hiding implementation details of
monadic sequencing so we can just think about writing our programs.

Anyway.  Unfortunately, proving theorems about monadic programs is marginally
more annoying.  Let's look at what happens, in the `ArrowElim` case, after we
unfold `typeSynth` and try to rewrite our hypotheses:

```lean4
  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := by
    match h with
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
      unfold typeSynth
      -- TODO

1 goal
...
IH_hf : typeSynth Γ f✝ = Except.ok (T✝.Arrow T)
IH_ha : typeCheck Γ a✝ T✝ = Except.ok ()
⊢ do
    let __x ← typeSynth Γ f✝
    match __x with
      | tt.Arrow ww => (fun a => ww) <$> typeCheck Γ a✝ tt
      | x => throw (toString "Can't synth" ...) =
  Except.ok T
```

Notice that we can't even make use of `IH_ha` - we have nothing shaped like
that equality to rewrite. That seems problematic.  But what's more, we seem to
freely mix value binding with raw monadic values like `Exception.ok`, and
`<-`-style do-binds.  The abstraction becomes a lot leakier at proof-time than
it does at compile-time; this kind of feels to me like I'm staring at
partially-disassembled C code or something.

::: margin-note
`bind` unfolds the raw `x >== f` typeclass operation down to, in this case,
`Except.bind`, which we then unfold again.  Slightly annoying that there isn't,
AFAIK, a way to do this generally for arbitrary `Monad`s.
:::
It'd be nice if Lean treated monads as enough of a special citizen to "see the
proof through the monad", but sadly not.  If we `simp [bind, Except.bind]` first,
we finish decomposing the world of computation down into the world of values.
Notice that any monadic sugar has now disappeared:

```diff-lean4
  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := by
    match h with
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
      unfold typeSynth; 
+     simp [bind, Except.bind]

1 goal
...
IH_hf : typeSynth Γ f✝ = Except.ok (T✝.Arrow T)
IH_ha : typeCheck Γ a✝ T✝ = Except.ok ()
⊢ do
-   let __x ← typeSynth Γ f✝
-   match __x with
+   (match typeSynth Γ f✝ with
+   | Except.error err => Except.error err
+   | Except.ok v =>
+   match v with
      | tt.Arrow ww => 
-       (fun a => ww) <$> typeCheck Γ a✝ tt
+      match typeCheck Γ a✝ tt with
+      | Except.error err => Except.error err
+      | Except.ok v => pure ww
      | x => throw (toString "Can't synth" ...) =
  Except.ok T
```

Now this just reads like a normal, non-monadic functional program, and we can
go back and apply our inductive hypotheses now with `simp [IH_hf, IH_ha]; rfl`.
`turn_complete`'s proof will be similar:

```lean4
  theorem turn_complete (h : Synths Γ e T) :
    turn Γ e T = .ok () := by
    have Hs := synth_complete h
    simp [turn, bind, Except.bind, Hs]
```

Of course, we'll probably have to unfold a bunch of monadic mechanism in other
proofs too, so if we teach `cronch` how to do it then we get that utility for
free too.  This change just adds `bind` to our simplification rewrite set; if
they're not helpful in a given situation they're just left unused.

```diff-lean4
 -- A goal can be discharged by `cronch f` if we can unfold f, and
 -- then are left with:
 -- 1) A trivial goal;
 -- 2) A goal that can be simplified before cronching
macro "cronch " f:ident : tactic =>
  `(tactic| (
    unfold $f:ident
    repeat' first
      | rfl
-     | simp [*]
+     | simp [*, bind, Except.bind])
...
  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := by
    match h with
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
+     cronch typeSynth
```

## `Turn`: the odd one out

Even though we proved `turn_complete`, we still need to handle the `Turn`
cases in `check_complete`:

```lean4
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := by
    match h with
    | .Turn Hs       =>
      have Hc := turn_complete Hs
      -- TODO

1 goal
h : Checks Γ e✝ T✝
Hs : Synths Γ e T
⊢ typeCheck Γ e T = Except.ok ()
```

::: margin-warning
I don't have a good HtDP template justification for doing this, unfortunately.
I suspect if we were following their design recipes exactly, we'd have to have
two kinds of expressions, ones that are checkable and ones that are inferable.
:::
Proving this is a little bit less mechanical because we have to think carefully
about how `typeSynth` (which `turn` calls) works: because we can't synthesize
every expression type -- in particular, `Lam`s -- we'll have to handle that case
separately.  This means pattern-matching on `e` to slice out that special case.

```diff-lean4
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := by
    match h with
    | .Turn Hs       =>
      have Hc := turn_complete Hs
+     cases e with
+     | Lam x b => sorry
+     | _ => sorry
```

The lambda case is pretty easy: in our context, our hypothesis of synthesizability
states `Hs : Synths Γ (Expr.Lam x b) T`.  However, we just said we can't synthesize
lambdas, and so we have something false in our context!  `contradiction` discharges
this.

What about the non-lambda case?  if we unfold `typeCheck`, our goal is transformed
into `turn Γ (Expr.Var v✝) T = Except.ok ()`: that's exactly the assumption that
`turn_complete` gave us!  So, the answer's waiting for us to apply directly; or, we
can simplify, rewrite, and discharge.

```diff-lean4
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := by
    match h with
    | .Turn Hs       =>
      have Hc := turn_complete Hs
      cases e with
+     | Lam x b => contradiction
+     | _ => cronch typeCheck
```

Why can't we just `cronch` outright?  Well, the tactic only knows about simplifying
the proof state, but what we had to do for `.Turn` was simplify the _control flow_
within the proof state.  But, nothing stopping us from being able to do that too!
While we're at it, let's also teach `cronch` to handle obviously-false propositions.

```diff-lean4
 -- A goal can be discharged by `cronch f` if we can unfold f, and
 -- then are left with:
 -- 1) A trivial goal;
 -- 2) A goal that can be simplified before cronching
 -- 4) A goal that can be case-split before cronching
macro "cronch " f:ident : tactic =>
  `(tactic| (
    unfold $f:ident
    repeat' first
-     | rfl
+     | rfl | assumption | contradiction
      | simp [*, bind, Except.bind, pure, Except.pure]
      | split))
```

::: tip
So in conclusion, our proof of completeness is a bunch of cronches:
```lean4
mutual
  theorem check_complete (h : Checks Γ e T) :
      typeCheck Γ e T = .ok () := by
    match h with
    | .ArrowIntro Hb  =>
      have IH_hb := check_complete Hb
      cronch typeCheck
    | .Turn Hs       =>
      have Hc := turn_complete Hs
      cronch typeCheck

  theorem turn_complete (h : Synths Γ e T) :
      turn Γ e T = .ok () := by
    have Hs := synth_complete h
    cronch turn

  theorem synth_complete (h : Synths Γ e T) :
      typeSynth Γ e = .ok T := by
    match h with
    | .Var HLookup     =>
      cronch typeSynth
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
      cronch typeSynth
    | .Ann He          =>
      have IH_he := check_complete He
      cronch typeSynth
end
```
:::

# The Soundness proof

OK, what about soundness?  The first thing we have to do is choose our theorem
templates.  For completeness, we dispatched on different ways to construct the
`Synths` and `Checks` propositions.  For soundness, we'll take a more traditional
strategy:

```lean4
@[simp]
def CheckSound (e : Expr) : Prop :=
  ∀ Γ T, typeCheck Γ e T = .ok () → Checks Γ e T

@[simp]
def SynthSound (e : Expr) : Prop :=
  ∀ Γ T, typeSynth Γ e = .ok T → Synths Γ e T

theorem sound (e: Expr) : SynthSound e ∧ CheckSound e := by sorry
```

a traditional theorem about program behaviour!  Since `Expr` is sort of the
"main character" of this theorem, as opposed to `Synth` and `Checks` sharing
the stage and requiring a bunch of thorny mutual recursion, our template is
going to involve dispatching on all the different ways to construct an `e`:
that's plain old induction on `e`!

One more step: a proof of a conjunction is a proof of the left and right-hand
sides.  We'll have to prove them separately.  So, our design recipe for soundness
proofs will look like:

```diff-lean4
theorem sound (e: Expr) : SynthSound e ∧ CheckSound e := by
  induction e with
  | Var v =>
+   let e := Expr.Var v
+   have Hss : SynthSound e := by sorry
+   have Hcs : CheckSound e := by sorry
+   exact ⟨Hss, Hcs⟩
  | Lam x b IH_b =>
+   let e := Expr.Lam x b
+   have Hss : SynthSound e := by sorry
+   have Hcs : CheckSound e := by sorry
+   exact ⟨Hss, Hcs⟩
  | App f a IH_f IH_a =>
+   let e := Expr.App f a
+   have Hss : SynthSound e := by sorry
+   have Hcs : CheckSound e := by sorry
+   exact ⟨Hss, Hcs⟩
  | Ann e t IH_e =>
+   let e := Expr.Ann e t
+   have Hss : SynthSound e := by sorry
+   have Hcs : CheckSound e := by sorry
+   exact ⟨Hss, Hcs⟩
```

If we can lean heavily on `cronch`, hopefully we can keep reusing that mechanism
here.  Hopefully we're right.

## `Cronch`ing in context

For completeness proofs, we were always cronching down the goal, which of
course was a statement that involved `typeCheck` and `typeSynth`.  Now, though,
those propositions are going to be in the _context_.  So, let's generalise our
macro to consume which hypothesis we want to cronch over. Let's make the syntax
like existing tactics, where we can optionally write `... at <some hypothesis>`.

```diff-lean4
- -- A goal can be discharged by `cronch f` if we can unfold f, and
+ -- A hypothesis `h` or goal can be discharged by `cronch f h` if we can unfold f, and
 -- then are left with:
 -- 1) A trivial goal;
 -- 2) A goal that can be simplified before cronching
 -- 4) A goal that can be case-split before cronching
+ open Lean.Parser.Tactic in
macro "cronch " f:ident loc:(location)? : tactic =>
  `(tactic| (
    unfold $f:ident $[$loc:location]?
    repeat' first
      | rfl | assumption | contradiction
      | (subst_vars; assumption)
-     | simp [*, bind, Except.bind, pure, Except.pure]
+     | simp [*, bind, Except.bind, pure, Except.pure] $[$loc:location]?
      | split $[$loc:location]?)
      <;> subst_vars)
```

## A first attempt at a soundness proof:

Let's see what happens when we try to establish soundness for variables:
Notice that we may have made a non-obvious choice for what we're proving:
we're going to prove, together, that `SynthSound e` and `CheckSound e`
hold.  (We'll see why doing this together is useful soon enough.)

```lean4
theorem sound (e: Expr) : SynthSound e ∧ CheckSound e := by
  induction e with
  | Var v =>
    let e := Expr.Var v
    have Hss : SynthSound e := by
      -- TODO

1 goal
v : String
e : Expr := Expr.Var v
⊢ SynthSound e
```

Remember that `cronch` was useful for crunching down statements of the form
`<implementation function> args = Except.value`.  We don't immediately have
anything shaped like that, so let's try exploring the goal and see what happens
if we break down `SynthSound`: after all, that's our only option!

We can see that `unfold SynthSound` leaves us with `∀ (Γ : Context) (T : Typ),
typeSynth Γ e = Except.ok T → Synths Γ e T`, which _does_ have that cronchable
form.  So let's intro those variables and hypothesis and see what comes next.

```diff-lean4
...
    have Hss : SynthSound e := by
+     unfold SynthSound
+     intros Γ T Hts

1 goal
...
+Γ : Context
+T : Typ
+Hts : typeSynth Γ e = Except.ok T
⊢ Synths Γ e T
```

That `Hts` hypothesis looks cronchable!  It's enough to discharge the proof.

So, our final SynthSound (.Var v) proof is:

```lean4
      unfold SynthSound; intros Γ T Hts -- introduce cronchable hypothesis...
      cronch typeSynth at Hts           -- cronch it...
      constructor; assumption           -- unwind the goal to the output of cronch
```

The checking proof ought to look pretty similar, too: if we introduce a hypothesis
to cronch in the same way, we get, in our context: `Htc : turn Γ e T = Except.ok ()`.
Notice that `Htc` isn't totally reduced down, but instead was transformed into
_another cronchable hypothesis_!  (This makes sense: one cronch for typeCheck
itself, and then another for the turn helper.)

```diff-lean4
    have Hcs : CheckSound e := by
+     unfold CheckSound; intros Γ T Htc
+     cronch typeCheck at Htc; cronch turn at Htc

1 goal
case h_2
...
Hss : SynthSound e
heq✝ : typeSynth Γ e = Except.ok T
⊢ Checks Γ e T
```

::: margin-note
Having the proof of synthesis around when proving checking, you can see, is
nice here, and that's partially why I wrote the proposition as I did.  It
becomes _critical_, though, when we start proving things that involve inductive
hypotheses.
:::
If we `constructor`  the goal, we're left with a `Synths Γ e T` - that's where
`Hss`, the _synthesis theorem we just proved_, comes into play.  Applying _that_
leaves us with `typeSynth Γ e = Except.ok T`, which is exactly in our context.

So, the proofs of `Var` looks like this:

```lean4
  | Var v =>
    let e := Expr.Var v
    have Hss : SynthSound e := by
      unfold SynthSound; intros Γ T Hts
      cronch typeSynth at Hts
      constructor; assumption
    have Hcs : CheckSound e := by
      unfold CheckSound; intros Γ T Htc
      cronch typeCheck at Htc; cronch turn at Htc
      constructor; apply Hss; assumption
    exact ⟨Hss, Hcs⟩
```

# Your turn: finish the soundness proofs

Hopefully we've built enough mechanism for you to try the remaining soundness
proofs. You'll have to figure out which inductive hypotheses are most useful to
you (looking at the inference rules will help you there), and of course for
`Lam` you'll have to remember that synthesis soundness holds vacuously.

That's about it from me: next time, we'll finish up Chapter 2 of LACI by leaving proof-land
for a bit and writing a pure monadic REPL interpreter.  After that: Chapter 3, and the
_really_ fun stuff!
