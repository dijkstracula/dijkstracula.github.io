---
layout: post.njk
title: "FRP in Lean: Generalizing `Signal`s and dependently-typed `Event`"
date: 2026-07-30
tags: [post, lean, reactive-programming, frp]
excerpt: "Squaring the circle to support every LTL connective in an FRP type"
series: lean-ltl
inlineCodeLang: lean4
series_title: "Refined events and trace-dependent signals"
draft: true
---

<script src="/js/frp/runtime.js"></script>

## Welcome back!

Last time we implemented a series of combinators that transformed not just data
values that might flow through a functional reactive program, but invariants
about that data.  The workhorse data type for this was a _refined signal_,
which was a time-varying value alongside a proof that a `StateProp` holds at
every time step:

{% lean "Examples/Ltl6.lean", "rsignal-stateprop" %}

We introduced, symmetrically, a _signal of refinements_, where at each time
step we bundle the signal's value with a local proof that that
timestep-dependent value maintains a given property.

Lastly, we saw that `RSignal.split` and `RSignal.collect` were the bridges
between these two worlds: `split` shards a refined signal into a signal of
refinements, and `collect` bundles up all the pointwise proofs into a single
global safety property:

```lean4
def RSignal.split :   (□ β) // inv  →  □ (β // inv) := ...
def RSignal.collect :  □ (β // inv) →  (□ β) // inv  := ...
```

In the next series of posts, our goal is to make sure we have the most
_general_ FRP interface: we'll be extending our design and at each step along
the way using Lean's type system to make sure we haven't introduced anything
unsafe in the process.

Today, we'll focus on the `□` and `◇` signal and event datatypes.

## Generalizing `RSignal`s to arbitrary LTL formulae

Take a look at the definition of an `RSignal` in the previous section. When we
construct an `RSignal`, notice that the safety property `inv` is of type
`StateProp`.  After staring at this data definition for several posts, this
started to strike me as a bit funny, because we take in `inv` and wrap it in
`⌜inv⌝`, which is instead the more general LTL `TraceProp`.

What this means is that our current design restricts the properties that an
`RSignal` can capture, and perhaps necessarily but perhaps unnecessarily. What
would it look like if we passed a `TraceProp` in directly?  Is that idea even
well-founded?

Okay, so suppose we made this change:

```lean4-diff
-abbrev RSignal (α : Type) (inv : StateProp α) :=
-  { s : Signal α // (□ ⌜inv⌝) s }
+abbrev RSignal (α : Type) (φ : TraceProp α) :=
+  { s : Signal α // s ⊨ φ }
```

::: margin-warning
Of course, the way that we prove `sig ⊨ φ` will be very different from how a
model checker would go about it.
:::
Do you remember `⊨`, the "models" operator from [earlier](/posts/lean-ltl-3)?
In the model-checking world, `s` is our model, `φ` is a formula, and `s ⊨ φ` is
a `Prop`; inhabitants of the subtype `{ s : Signal α // s ⊨ φ }` are the models
satisfying that proposition.  Lean lets us take a model-checking statement and
restate it as part of the Signal's type!  

With this change, `RSignal` is now an arbitrary signal, satisfying an arbitrary
trace property `φ`.  This property could relate different points in the trace,
or even include quantifiers, which we couldn't previously express.  This is
clearly more general than what we had previously!

### Our first TraceProp-Signal

For instance, here's a simple TraceProp that states the finite difference of a
`Signal Float` (say, a temperature sensor from [before](/posts/lean-ltl-4))
doesn't execeed some threshold: clearly this requires not just speaking about a
current value but also its subsequent one:

{% lean "Examples/Ltl7.lean", "next-change-is-small" %}

::: margin-warning
All safety properties begin with `□`, but not every property that begins with
`□` is a safety property.  Pause and ponder and see if you can come up with one
(hint: it will probably involve _multiple_ temporal operators).
:::
Clearly this can't be written in the form `□ ⌜inv⌝` because we need to look at
multiple points in time; however, it _is_ still a safety property in that it
can be refuted by a finite trace.

<div id="frp-temperature-refocus"></div>
<script>
(() => {
const temp = t => 20 + Math.sin(t);
FRP.renderRefocus(
  document.getElementById('frp-temperature-refocus'),
  {
    ticks: 10,
    window: 2,
    initialTick: 2,
    input: temp,
    f: ([now, next]) => Math.abs(next - now),
    label: 'temp',
    outLabel: '|next − now|',
    format: value => value.toFixed(2),
  }
);
})();
</script>

### Updating our refined signal syntax

Okay, instead of writing `RSignal α P`, we'd now explicitly write `RSignal α (□
⌜P⌝)`, so this means with our syntax transformers, a `□ a // inv` would need to
be written as `□ a // □ ⌜inv⌝`.  This does not please me, since the whole point
of punning on `□`-the-LTL-proposition and `□`-the-FRP-datatype was to treat
them as one and the same.

So, let's leave the `//`-refinement syntax as "legacy" - this way we don't have
to rewrite every signal type, and we can keep a single `□`. This just
necessitates changing the macro to expand out into the legacy "always,
pointwise invariant" form.

```lean4-diff
 macro_rules (kind := refinedSig)
-  | `(□ $α // $inv) => `(RSignal $α $inv)
+  | `(□ $α // $inv) => `(RSignal $α (□ ⌜$inv⌝))

 macro_rules (kind := outerRefinedSig)
-  | `((□ $α) // $inv) => `(RSignal $α $inv)
+  | `((□ $α) // $inv) => `(RSignal $α (□ ⌜$inv⌝))
```

TODO: `□ $α ⊨ $φ`

## Faking `RSignal` as a Functor

We discussed last time that we can't make `RSignal` an instance of the
typeclass `Functor`, because `RSignal` has a dependent type `(α : Type) →
(StateProp α) → Type`, which won't fit `Functor`'s single-argument `Type →
Type` shape.  (We broadly say that `RSignal` is _indexed_ on `StateProp`.)

The intuition here is that when we map over a plain old `Signal`, we expect to
be able to transform the base type (say, mapping over a `Signal Float` with
`round` to yield a `Signal Int`), and so `Functor`'s `Type → Type` shape makes
sense.  But an `RSignal` also expects to be able to change the `(StateProp α)`
invariant, which isn't captured in the `fmap` signature `(α → β) → f α → f β`,
which only speaks about the base type.

::: note
If we were more intolerable, and wanted to throw around category-theoretic
terminology: we'd point out that a functor is a mapping between categories.  An
_endofunctor_ behaves like a function that starts and finishes in the same
category.  Plain old `Signal`s type constructor takes a type `α` and produces a
type `Signal α`.  Both `α` and `Signal α` are types (of Lean type `Type`), so
_Signal is an endofunctor over the `Type` category_.  (A sort of type
constructor that took a `Type` and produced a `Prop` would _not_ be an
endofunctor, by contrast.)

With this information you can now be officially the life of the party.
:::

We can at least, though, add a custom operator to replace the `<$>` we don't
get to actually define:

```diff-lean4
+ infixr:100 " <$$> " => RSignal.map
```

Going forward, I'll use our "dependent fmap" operator `<$$>` in place of
`RSignal.map` whenever possible.

### Partial application of `<$$>` is a _signal transformer_

Remember that `<$$>` transforms signal values in a pointwise manner: for
a dependent function `f` and a refined signal `s`, `f <$$> s` means that at
each timestep, `s i` gets turned into `f (s i)`.   

`f <$$> s` is a _transformed signal_: whatever refinement `pre` that `s` had
previous to the application is replaced by `post`, the refinement of `f`.

::: margin-note
A clearer way to write this would be `f <$$> ·`; remember that `·` is the
anonymous function argument, so this expression is the same as `fun s => f <$$>
s`. 
:::
Let's put aside the concrete signal `s` for a moment and look at the partial
expression `f <$$>`, without a particular `s`.  This is a _signal transformer_:
we apply `s` to it to produce a new signal, transformed.

What type does a signal transformer have?  Let's fix some particular `f` and
take a look:

```lean4
def incr : (i : {i : Int // i ≥ 0}) → {i : Int // i > 0} := fun i => ⟨i.val + 1, by lia⟩
#check (incr <$$> ·) -- (□ Int // ⌜· ≥ 0⌝) → (□ Int // ⌜· > 0⌝)
```

Here, `LTL.atom (· ≥ 0)` is our _precondition_ and `LTL.atom (· > 0)` our
_postcondition_, with `(incr <$$> ·)` the bridge between the two.
