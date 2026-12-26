---
layout: post.njk
title: "FRP in Lean: Generalizing temporal contracts"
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

TODO: connective tissue

In the next series of posts, our goal is to make sure we have the most
_general_ FRP interface: we'll be extending our design and at each step along
the way using Lean's type system to make sure we haven't introduced anything
unsafe in the process.  With the most general FRP interface we will hopefully
be able to write the most interesting FRP programs!

Today, we'll focus on what kind of invariants we can express in `Signals`; this
is saying the same thing as asking "how rich can our LTL `□` propositions be".

## A reactive program with non-pointwise specifications

The only math that actually matters today is linear algebra.  Let's imagine we
were going to model a hardware
[matmul](https://numpy.org/doc/stable/reference/generated/numpy.matmul.html)-like
operation as a functional reactive program.  We'd probably want to begin with
something simple, like a dot product.

FRP gives us a really nice way to write a dot product: suppose our hardware
allows us to read one vector value per clock tick.  We can then emit the dot
product synchronously: at each time step two values come in, which we multiply
together and add to an accumulator.

## Generalizing `RSignal`s to arbitrary LTL formulae

Take a look at the definition of an `RSignal` in the previous section. When we
write down the type of an `RSignal`, notice that the safety property `inv` is a
non-temporal proposition of type `StateProp`.  Using `⌜...⌝`, `inv` gets lifted
into an atomic LTL proposition, and then the `□` "always" operator gets slapped
in front of it.

```
Signal α // (□ ⌜inv⌝) s
                \-/
                 ^--------- "a predicate over a state..."
               \---/
                 ^---------"...lifted into an LTL TraceProp..."
             \-----/
                ^-----------"...always holds."
```

What this means is that our current design restricts the properties that an
`RSignal` can capture: if we can't express our invariant as a `StateProp`, we
can't construct an `RSignal` that makes use of it. What would it look like if
we passed a `TraceProp` in directly?  Is that idea even well-founded?

Okay, so suppose we made this change:

```diff-lean4
-abbrev RSignal (inv : StateProp α) :=
-  { s : Signal α // (□ ⌜inv⌝) s }
+abbrev RSignal (φ : TraceProp α) :=
+  { s : Signal α // s ⊨ φ }
```

Do you remember `⊨`, the "models" operator from [earlier](/posts/lean-ltl-3)?
Back then, we interpreted LTL formulas over execution traces; if `t` is a trace
and `φ` is an LTL formula, `t ⊨ φ` is a proposition that states that that the
trace `t` satisfies the LTL formula `φ`. 

Since then, we introduced our reactive programming primitives, so `⊨` can be
read differently: if `s` is a `Signal` and `φ` is a `TraceProp`, then `s ⊨ φ`
is a proposition that states that the signal satisifies the TraceProp.

Under the LTL-types-FRP correspondence, a richer fragment of LTL means we can
specify richer properties of reactive programs.  Now, that property could
relate different points in the trace to each other, or even include nested LTL
quantifers, which we couldn't previously express. This is clearly more general
than what we had previously!

::: margin-note
For instance, Lean's not a mind-reader: it won't check that the proposition
captures the behaviour we _thought_ we wrote down!
:::
Making a formal language more expressive better be done carefully, though.  If
we are not extremely diligent about how we make types more expressive, we could
open the door to _soundness bugs_.  Luckily, because we have modeled LTL as a
_shallow embedding_ in Lean's own type system, the way our LTL formula language
is checked is the same as Lean propositions, we should hope that completely
eggregious violations simply wouldn't typecheck.

### Our first TraceProp-Signal

For instance, here's a simple `TraceProp` that checks whether the finite
difference of a `Signal Float` (say, a temperature sensor from
[before](/posts/lean-ltl-4)) stays within some threshold. This requires
speaking not just about the current value, but also its subsequent one. 

{# TODO: {% lean "Examples/Ltl7.lean", "next-change-is-small" %} #}

(This might be useful in our temperature sensor example from a few posts ago:
maybe those sensors are part of an ice machine that makes clear ice for
cocktails; if formally specifying that the rate of water cooling has a strict
upper bound isn't a good use of our efforts than I don't know what is!)

::: margin-warning
All the safety properties we've seen begin with `□`, but not every property
that begins with `□` is a safety property.  Pause and ponder and see if you can
come up with one (hint: it will probably involve _multiple_ temporal
operators).
:::
`changesAlwaysSmall` can't be written in the form `□ ⌜inv⌝`: its inner
predicate relates multiple points in time, whereas `⌜inv⌝` can only inspect
the current value. It is nevertheless a safety property. As soon as one pair
of consecutive readings differs by more than `δ`, a finite prefix witnesses
the violation, and no continuation of the trace can repair it.

Take a look at the widget below: at each time step, `temperature` has some
particular `Float` value. We can think of `nextChangeIsSmall` as observing the
current and subsequent values and producing a `Prop` about that pair.
`changesAlwaysSmall` makes the same statement at _all_ timesteps of the input
signal.

<div id="frp-temperature-refocus"></div>
<script>
(() => {
const readings = [4.0, 3.0, 2.2, 1.5, 0.95, 0.55, 0.25, 0.1];
const temp = t => Math.max(0, 0.1 * Math.sin(t) + (readings[t] ?? 0));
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

::: warning
`FRP.next` appearing in the _specification_ does not give the implementation
advance knowledge of its input. An online monitor checks the transition from
`t` to `t + 1` only after the latter sample arrives. That incurs a one-sample
delay; it does not use a future input to compute a present output. Such a
monitor can report only "no violation so far," though—not prove the property
over an infinite external sensor stream. That stronger guarantee must come
from a verified producer or an assumption about the environment.
:::

For a small concrete example, let our sensor start at `4.0` degrees and cool
in progressively smaller steps until it reaches `0.0`, then hold steady.
The cooling rate varies, but we can prove that every change is at most one degree, then
bundle the sensor with that proof to produce our first `RSignal` indexed by a
general `TraceProp`:

{# TODO: {% lean "Examples/Ltl7.lean", "safe-temperature" %} #}

The arithmetic proof is a little noisier than the property itself: we check
the eight cooling steps and the remaining constant tail, letting
`native_decide` calculate the concrete `Float` differences. The final
definition is the important part: `safeTemperature` contains both the signal
and evidence that the entire signal satisfies `changesAlwaysSmall 1.0`.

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

```diff-lean4
 macro_rules (kind := refinedSig)
-  | `(□ $α // $inv) => `(RSignal $α $inv)
+  | `(□ $α // $inv) => `(RSignal $α (□ ⌜$inv⌝))

 macro_rules (kind := outerRefinedSig)
-  | `((□ $α) // $inv) => `(RSignal $α $inv)
+  | `((□ $α) // $inv) => `(RSignal $α (□ ⌜$inv⌝))
```

What's a good syntax for `Signal`s that model arbitrary LTL propositions? `□ α
⊨ φ` captures that pretty nicely, so let's add the appropriate syntax
transformers to make that happen:

```lean4
syntax (name := traceRefinedSig) signalTree " ⊨ " term:51 : term

macro_rules (kind := traceRefinedSig)
  | `(□ $α ⊨ $inv) => `(RSignal $α $inv)
```

## Faking `RSignal` as a Functor

We discussed last time that we can't make `RSignal` an instance of Lean's
built-in typeclass `Functor`, because `RSignal` has a dependent type `(α :
Type) → (StateProp α) → Type`, which won't fit `Functor`'s single-argument
`Type → Type` shape.  (We broadly say that `RSignal` is _indexed_ on
`StateProp`.)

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
It's a black box that represents "a diff" to the values of a signal; we apply
it to some signal `s` to it to produce a new "patched signal".

What type does a signal transformer have?  Let's fix some particular `f` and
take a look:

```lean4
def incr : (i : {i : Int // i ≥ 0}) → {i : Int // i > 0} := 
  fun i => ⟨i.val + 1, by lia⟩

#check (incr <$$> ·) -- (□ Int // ⌜· ≥ 0⌝) → (□ Int // ⌜· > 0⌝)
```

Here, `LTL.atom (· ≥ 0)` is our _precondition_ and `LTL.atom (· > 0)` our
_postcondition_, with `(incr <$$> ·)` the bridge between the two.  We can
think of the precondition as the necessary condition to "apply the patch"
to the input signal, and the postcondition the fact that will always be
true of a patched signal.
