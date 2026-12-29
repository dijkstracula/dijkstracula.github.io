---
layout: post.njk
title: "LACI in Lean: proving soundness and completeness"
date: 2026-12-30
tags: [post, lean, laci]
series: Notes on `Logic and Computation Interwined` in Lean
series_title: "Verifying LACI's verifiers"
inlineCodeLang: lean4
draft: true
---

Welcome back! Last time we implemented part of Chapter 2 of Logic and
Computation Intertwined, but in Lean.  What we built can be checked out on
Github
[here](https://github.com/dijkstracula/proust-lean/tree/70ca0e7765ef4a9260e8df25b3054295dfe97c82).

We got as far as formalizing the inference rules for the [simply-typed lambda
calculus](https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html) and
wrote type checking and synthesis functions that we _believe_ adhere to those
rules.  In this post we'll prove it!

# Proving our checker and synthesizer correct

OK! Time to prove that our implementations of `typeCheck` and `typeSynth`
behave according to our inference rules.  The goal for this post is to prove
the synthesis function correct, and to set up enough mechanism to you to prove
type checking correct on your own if you like.  So, by the end of the post,
we'll have discharged:

```lean4
theorem typeCheck_correct :
  typeCheck Γ e T = .ok () ↔ Checks Γ e T := by sorry

theorem turn_correct :
  typeSynth Γ e = .ok T ↔ turn Γ e T = .ok ()

theorem typeSynth_correct :
  typeSynth Γ e = .ok T ↔ Synths Γ e T := by sorry
```

Informally, we can think of these propositions as stating that the type
synthesis implementation faithfully implements the specification (which we
translated from the STLC's inference rules last time).

# A HtDP design recipe for proofs of `Checks` and `Synths`

Every student I ever TAed in UBC's CPSC 110 class complained about having to
write data definition templates before they could just start coding.  It
usually paid off to do so though; let's eat our vegetables and do the same
here.  Our goal here is to be able to answer the following: if I need to write
a proof about one of `Checks`, `Synths`, `typeCheck`, or `typeSynth`, what's
the high-level structure of the proof that we should start from?

## A template for proofs of `typeCheck` and `typeSynth`.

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

## A template for proofs of `Checks` and `Synths`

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

  theorem some_turn_theorem (h: Synths Γ e T) := sorry -- TODO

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

  theorem some_turn_theorem (h: Synths Γ e T) := 
+   have Hs := synth_complete h
+   sorry -- TODO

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

# Scaffolding our proofs

Let's do the same thing as before: We're really proving two theorems in one
here: the forward direction of the iff is our soundness proof, and the reverse
direction is completeness.  

```diff-lean4
 theorem typeCheck_correct : ∀ Γ e T,
   typeCheck Γ e T = .ok () ↔ Checks Γ e T := by
-    sorry
+    intros Γ e T ; constructor
+    case mp => -- soundness
+      sorry
+    case mpr => -- completeness
+      sorry

 theorem typeSynth_correct : ∀ Γ e T,
   typeSynth Γ e = .ok T ↔ Synths Γ e T := by
-    sorry
+    intros Γ e T ; constructor
+    case mp => -- soundness
+      sorry
+    case mpr => -- completeness
+      sorry
```

Since soundness and completeness are really two distinct statements, we'll work
inside two helper theorems for each, which the main theorem will defer to.

```diff-lean4
 theorem typeChecks_correct : ∀ Γ e T,
   typeSynth Γ e T = .ok () ↔ Synths Γ e T := by
     intros Γ e T ; constructor
+    case mp => -- soundness
-      sorry
+      exact typeCheck_sound Γ e T
+    case mpr => -- completeness
-      sorry
+      exact typeCheck_complete Γ e T

 theorem typeSynth_correct : ∀ Γ e T,
   typeSynth Γ e = .ok T ↔ Synths Γ e T := by
     intros Γ e T ; constructor
+    case mp => -- soundness
-      sorry
+      exact typeSynth_sound Γ e T
+    case mpr => -- completeness
-      sorry
+      exact typeSynth_complete Γ e T
```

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

  theorem turn_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := sorry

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
    typeCheck Γ e T = .ok () :=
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
    typeSynth Γ e = .ok T :=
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

## Slightly thornier: cutting through the monadic mechanism

Something that I love about Lean is that, like Haskell, you can very naturally
separate out pure computation from side effects monadically, while making the
syntax look as imperative as possible.  We saw this with `let x <- e`-style
monadic binding instead of ordinary value binding via `let x := e`. (Did you
know that Lean also has a `let mut` mutable binding mechanism too?)  The
language is in general pretty good at hiding implementation details of monadic
sequencing so we can just think about writing our programs.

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
`turn_complete` gave us!  So, the answer's waiting for us to apply directly.

::: tip
So in conclusion, our proof of completeness is:
```lean4

mutual
  theorem check_complete (h : Checks Γ e T) :
    typeCheck Γ e T = .ok () := by
    match h with
    | .ArrowIntro Hb  =>
      have IH_hb := check_complete Hb
      unfold typeCheck; simp;
      exact IH_hb
    | .Turn Hs       =>
      have Hc := turn_complete Hs
      cases e with
      | Lam x b => contradiction
      | _ => unfold typeCheck; exact Hc

  theorem turn_complete (h : Synths Γ e T) :
    turn Γ e T = .ok () := by
    have Hs := synth_complete h
    simp [turn, bind, Except.bind, Hs]

  theorem synth_complete (h : Synths Γ e T) :
    typeSynth Γ e = .ok T := by
    match h with
    | .Var HLookup     =>
      unfold typeSynth; rw [HLookup]
    | .ArrowElim Hf Ha =>
      have IH_hf := synth_complete Hf
      have IH_ha := check_complete Ha
      unfold typeSynth; simp [bind, Except.bind]
      simp [IH_hf, IH_ha]; rfl
    | .Ann He          =>
      have IH_he := check_complete He
      unfold typeSynth; rw [IH_he]
      rfl
end
```
:::

# The Soundness proof

OK, what about soundness?  The first thing we have to do is choose
our theorem templates.  For completeness, we dispatched on different
ways to construct `Synths` and `Checks`.  However, look at our theorem
scaffolding:

```lean4
mutual
  theorem check_sound (h: typeCheck Γ e t = .ok ()) :
    Checks Γ e t := by sorry

  theorem turn_sound (h: turn Γ e T = .ok ()) :
    Synths Γ e T := by sorry

  theorem synth_sound (h: typeSynth Γ e = .ok T) :
    Synths Γ e T := by sorry
end
```

Our initial hypotheses don't involve propositions but the results of actually
running the type checker and synthesizer at runtime.  This is a lot closer to
a traditional theorem about program behaviour!  Since `Expr` is sort of the 
"main character" of those functions, our templates are going to involve dispatching
on all the different ways to construct an `e`:


