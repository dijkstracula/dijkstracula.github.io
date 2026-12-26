---
layout: post.njk
title: "FRP in Lean: LTL modalities as FRP algebraic structures"
date: 2026-08-30
tags: [post, lean, reactive-programming, frp]
excerpt: "you can't spell 'comonoid in the category of endofunctors' without 'fun'"
series: lean-ltl
inlineCodeLang: lean4
series_title: "Modalities as algebras"
draft: true
---

<script src="/js/frp/runtime.js"></script>

## Welcome back!

Last time we implemented a series of combinators that transformed not just data
values that might flow through a functional reactive program, but invariants
about that data.  We implemented this with _refined signals_, which was a pair
consisting of an `FRP.Signal` (a time-varying value), alongside a proof that a
`StateProp` holds at every time step.  Here's the data definition we landed on.

{% lean "Examples/Ltl6.lean", "rsignal-stateprop" %}

Remember that the subtype operator `//` binds loosely, so we'd read this as
`(Signal α) // (□ ⌜inv⌝)`: "A time-varying `a`, such that `inv` always holds".

We introduced, symmetrically, a _signal of refinements_, where at each time
step we bundle the signal's value with a local proof that that
timestep-dependent value maintains a given property.  We'd read this as `Signal
(α // (□ ⌜inv⌝))` - just a different parentheses rebalancing.

Lastly, we saw that `RSignal.split` and `RSignal.collect` were the combinators
that let us "rebalance parentheses": the former shards a refined signal into a
signal of refinements, and the latter bundles up all the pointwise proofs into
a single global safety property:

```lean4
def RSignal.split :   (□ β) // inv  →  □ (β // inv) := ...
def RSignal.collect :  □ (β // inv) → (□ β) // inv  := ...
```

So this is pretty cool, and at this point we could start implementing
interesting functional reactive programs!  However, this API was less
"formally-designed" than, say, "hatched": we noticed that there was something
interesting when we rebalanced parentheses in the `Signal` type, but there
could well be other imporant principles hiding if we're willing to spend a bit
more time being principled.

It certainly feels like there's some underlying algebraic structure here. In
the next few posts, we're going to do a generalisation exercise to uncover just
that structure.  The intention here is, at the end of the exercise after a ,
for us to have "mined" a correct and complete FRP library API from that
underlying structure, so that in future posts we can start writing _really_
interesting programs.

## Events, Monads, and composing witnesses

Back when we defined `Event`s we made them part of Lean's `Functor` typeclass.
We hinted at a bit more generality than what's actually there.

{% lean "LtlFrp/FRP/Simple.lean", "event-functor" %}

### What does "and then" mean in a reactive program?

If I'm a user or agent or some sort of external entity, 

## Signals, Comonads, and Tralfamadorians

We've seen earlier in this series -- and you've almost certainly seen elsewhere
in the world -- that monads are values that you can put into a computational
context, and sequence operations over those values.  (To be a proper monad, you
also need to behave like one, by always following the _monad laws_, but mere
mortal programming languages like Scala or Haskell make it difficult to prove
that a given monad follows those laws.  The devil's always in the
dependently-typed details.)

::: margin-note
Embedded proofs of satisfying algebraic laws are also part of Lean's [lawful
variants](https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Laws/#LawfulMonad___mk).
:::
{% lean "LtlFrp/Structures.lean", "monad" %}

## A Signal doesn't make sense as a Monad, but it does as something else

Is a `Signal` a monad?  Well, anything can be made a monad if you try hard
enough, but does it make _sense_ to to make `Signal` one?  I can certainly
write `pure` and `bind` to operate on `Signal`s:  

`pure : a → m a` lifts a value into a context. Our `Signal` API has a
function with that signature: that's `Signal.const : α → Signal α`. This
typechecks, of course, and the fact that we independently arrived at "create
a constant time-varying value" kind of points to there being some utility in
it being our `pure`.  But, what `Signal`s are really about is the opposite: at
all points in time, be able to extract that time-varying value out of the
context.

Similarly, `bind : m a → (a → m b) → m b` is also kind of unsatisfying.  We
don't have an existing `Signal` function with this type signature, but we could
invent one:

::: margin-note
Monad zoologists might notice that this is actually the `Reader` monad: "give
me an environment and I'll produce a value".  In that setting, it makes sense
that the "selector" value, which is the time step for us, is reused.
:::
{% lean "LtlFrp/FRP/Simple.lean", "signal-bind" %}

Let's unpack what this does: at each time `t`, we use the input `Signal`'s current
value to choose a `Signal β`, and then samples _that_ `Signal` _at the same time_.
That's kind of interesting, in that maybe value-dependent signal selection might
be useful somewhere.  But, the time `t` is shared: `bind` doesn't introduce any
waiting or delay.  

Think about your favourite monad like `IO`: `bind` acts like a "and then, ..."
sequencing combinator.  Monad sequencing says, "given this value, what
computation should happen next?"  Intuitively, we'd want `bind` to offset time
somehow!  But by contrast, this `bind` is still pointwise and only ever talks
about "what happens at time `t`".

So, it kind of makes sense that we never tried to make `Signal`s monadic.  What
would have been the point?  We don't get any additional benefit or deeper
insights from the extra algebraic structure, and in some sense what we want is
the opposite of what a monad gives us.

In this section we'll invent an "opposite day monad" algebraic structure from
first principles and then show that this whole time, `Signal`'s API is in fact
that structure's.  And, critically, we'll prove in Lean that its behaviour
follows its "anti-monad" laws.

::: margin-note
Playing the "flipping-the-arrows-around" game might feel a bit arbitrary but I
promise there's a deep category-theoretic reason why it's a well-founded thing
to do.
:::
A dual of a thing is like the opposite of that thing.  So, to figure out what
the dual of a monad might be, let's take `pure` and `bind`, and flip the
direction of its function type arrows (even nested ones).  So, some function `α
→ (β → γ) → δ` becomes `δ → (γ → β) → α`.

## `extract` is the dual of `pure`

To write the type of the dual of `pure : α → M α`, we reverse the one arrow in
the function signature, yielding `a ← M a`, which is better written as `M α →
α`. Intuitively: if `pure` injects a value into a context, `pure`'s dual
extracts a value out of a context. So, let's name this function `extract`. 

Because a Signal, by the LTL-FRP correspondence, is a `□`-type: it must always
have a current value, and it's `extract` that lets us read that value out.

Have we ever written a function that looks like that?  Certainly!  `Signal.now
: Signal a → a` produces the signal's value at the current time step.

{% lean "LtlFrp/FRP/Simple.lean", "now" %}

## `duplicate` is the dual of `join`

::: margin-note
Of course, you should take a minute and think about how you might implement
`bind` in terms of `join`.
:::
`join` isn't strictly part of the definition of a monad, but it's certainly
adjacent: `join` has type `M (M α) → M α` and is a "flattening" operation:
given two nested monads, product a single one.  (You can see how this might be
used in implementing `bind`, given that that function is sometimes called
`flatMap`!)

::: margin-note
This should remind you of the nested `Signal (Signal β)` we stumbled into in
our half-baked `bind` implementation.
:::
The dual of `join` would have to be typed `M α → M (M α)` by our arrow-flipping
rule.  Here we are "un-flattening" the context by having a "context-producing
context".

Do we have anything like a "signal-producing signal"?  Not exactly as written,
and it's not even necessarily clear what that might mean at first glance.

```lean4
def sig_producing_sig (s : Signal (Signal α)) : Signal α => sorry /* TODO */
```

Luckily, because a `Signal a` is so generic a type, there's really one one
direction we can go to produce a `Signal (Signal a)` out of one.  `a` is some
arbitrary type, so by
[parametricity](https://www.khoury.northeastern.edu/home/cmartens/Courses/7400-f24/readings/theorems-for-free.pdf)
we have to leave those elements alone (what can we do to construct or transform
an arbitrary value of an arbitrary type?)

By contrast, remember that `Signal` is a `Time → α`, and `Time` is a concrete
type: What if our outer `Signal` produced `Signal`s that somehow varied in
time?  One useful candidate's already in our API: take a look at `Signal.drop`:

{% lean "LtlFrp/FRP/Simple.lean", "drop" %}

As written, this consumes an offset and a `Signal`, and skews that `Signal` by
that amount of time.  This _is_ kind of a "signal-producing machine": given an
input timestep and a signal, shift that signal.  But look at how the return
type changes when we move `t` from being a parameter of `drop` to a parameter
of the returned anonymous function:

{% lean "LtlFrp/FRP/Simple.lean", "drop_v2" %}

These two functions are identical but their interpretations are very different:
`drop` now produces a sort of "time-varying time-varying value": at each `t`,
produce the `Signal` shifted backwards by `t`.  So, let's try `Signal.drop` as
our `duplicate`.  

::: note
You might wonder if `Signal.drop` is the unique conclusion we could draw from
the type signature `Signal a → Signal (Signal a)`.  For instance, we could
imagine writing a silly implementation of `duplicate` whose signal-of-signals
just returns the input `Signal` at all time steps; this feels "wrong" but still
typechecks.

Really, any operation on time steps would technically typecheck, so `s (n +
n')` could just as easily be the implementation we want as, say, `s (n + n' +
42)` or `s 0` and so on.  One thing that all those _other_ implementations don't
have is that `drop` adheres to the identity and associativity laws for time,
which feels promising...
:::

## Deriving the dual of `bind`

::: margin-note
Let's rename `α` and `β` just so they still represent "the input type" and "the
output type" respectively.  This _alpha conversion_ renaming is always free
to do, so long as we're not shadowing existing type variables that might be
"in scope".
:::
Reversing `bind: M α → (α → M β) → M β` gives us `M β → (M β → α) → M α`.
Notice that the only difference becomes the type of the transformation function
we pass it (the second argument).  

### Comparing `bind` and "`co-bind`"'s function arguments

`bind`'s function argument, `(α → M β)`, consumes the "unwrapped" `α` value
from the monad and then uses it in the construction of a fresh monad.  In
short, "value in; context out".  We can also think of a bind operationally, in
terms of "`map` and then `join`": mapping over a monad `M a` with a `(α → M β)`
produces a nested `M (M β)`, which we can flatten down with `join` into a final
`M β`. So, `bind m f = join (map m f)` (or `bind f = join ∘ map f` if you're
feeling point-free).

Here, on the other side, a `(M α → β)` function consumes the context directly,
producing a single unwrapped value that then gets rewrapped on the way back
out.  In short, "context in, value out".  

### Implementing "`cobind`" in terms of `duplicate`

Okay, we have a rough idea of what the types for `cobind` mean.  How do we
write this function down?  The key's in using `duplicate` and playing the "flip
the arrows" game once more with our operational interpretation: 

We said earlier that `bind` is "`map` composed with `join`".  Flip this around
and substitute `join`'s dual: we're left with a guess that `cobind` is
"`duplicate` composed with `map`". Let's see if the types work out:  

Starting with a `M α`, we `duplicate` into a `M (M α)`.  We then `map` over all
the duplicated `M a`s, and for each one, producing a single `β`.  `map` will
then lift each `β` back up into a final `M β`.

So, we could write this function as `cobind cm f = map f (duplicate cm)` - hey,
if we flipped the order of `cm` and `f`, then we have `cobind f cm = map f
(duplicate cm)`, which is `cobind f = map f ∘ duplicate`!  That's an extremely
satisfying dual to `bind f = join ∘ map f`, just as we had hoped.

Okay, but what does this function _mean_?  The use of `duplicate` gives us,
like we discussed earlier, an infinite series of offset-in-time `Signal`s, each
of which is handed to our `f` to summarize down to a single value, queryable in
its own fresh `Signal`.

For this reason we call "`cobind`" `extend`.  With `extend`, we can look at a
local neighbourhood around each point in time, and compute a new value based on 
that context.

## Deriving the comonad laws from our one weird trick

Unsurprisingly, the dual of a monad, which we just reinvented here, has a name:
it's a `comonad`.  All right, let's bundle this up into a Lean typeclass as we
did with `Monad` above - for the propositions about left and right identity,
and associativity, play the "invert the arrows" game three final times:

::: margin-note
Where we'd use `m` to speak about an arbitrary monad, we'll use `w` for an
arbitrary comonad.  I guess because it's an upside-down `m`?
:::
{% lean "Examples/Ltl7b.lean", "comonad_v0" %}

`rid` is kind of my favourite here:  The monadic version says "sequence a pure
lifting step into a monad `ma` and you get back the original monad".  The
comonadic version says "extend a comonad `wa` out to infinity by just
performing the point-read extraction and you get back the original `wa`".

::: margin-note
Hey, remember when we plucked identity and associativity as "things we might
want" out of thin air a few minutes ago?  Sorry about that, but the comonad
laws have actually been about combining time offsets this whole time.
:::
What _is_ annoying though is that we call these "identity" and "associativity",
the propositions don't actually look at all like statements about identities
and associativity.  We might have expected the laws to look like "`<something>
⊕ f = f`", "`f ⊕ <something> = f`", and "`f ⊕ (g ⊕ h) = (f ⊕ g) ⊕ h`", for any
well-typed `f`, and well-chosen `<something>`s and `⊕`s.

## You could have invented the coKleisli category

Kleis-_what_?  Categ-_who_??  Ok never mind, let's just solve for the way to
write these laws more tidily.

Our goal for this section is to be able to write `lid`, `rid`, and `assoc`
in terms of some operator `⊕`, for which those theorems really do look like
identity and associativity.  Our strategy is going to be this: 

Notice that the shape of the laws with `⊕` in the previous section don't
actually mention a particular comonad `wa`, but only how functions in the
`Comonad` typeclass and some function `f` interact.  This is in contrast to our
current laws have `wa` sprinkled around on both sides of the equality.  So, not
only will our "new and improved comonad laws" actually look like the algebraic
properties they're supposed to express, but they'll in some sense be more
general since by writing them without `wa` we'll be "removing a degree of
freedom" from the propositions.

Of course, the comonad laws actually _do_ need to talk about a `wa`, so we're
going to banish it from our laws by partial application: if we can figure out
how to write, say, `(f ⊕ <something>) wa = f wa`, we can drop the argument on
both sides and leave things written in a point-free manner.

### Sketching `⊕` with the identity laws

Since `rid` is my favourite of the two identity laws, let's start with seeing
how we can banish `wa` from `extend wa extract = wa`.  If this could be
slightly rearranged to `<something> wa = wa`, then we could "cancel `wa` on
both sides", so we'd be left with `<something> = id`.  Problem is, of course,
`wa` is in the middle of a larger expression, and while function application
has many properties commutativity isn't one of them.

What we _could_ do, though, is implement some new `extend'` function that simply
flips its two input arguments: Then, we'd truly have `extend' extract wa = wa`
and we'd be well on our way.

{% lean "Examples/Ltl7b.lean", "extend'" %}

OK, cool!  Written in this form, `rid: extend' extract wa = wa` is our new
right identity; we're now free to drop `wa` on both sides, which leaves us
as `extend' extract = id`.  That in itself is a neat property.

Here's one last thing we can do: compose both sides with a given `f`: now we
have `f ∘ extend' extract = f ∘ id`.  This is exactly the shape we are after!  We
started wanting `f ⊕ <something> = f` and now we've got something shaped just
like that.

What about `lid`?  Looking back at the original statement, `extract (extend' f
wa) = f wa`, we can see `wa` is the final position on both sides of the
equality already; That's almost the form we want!  We just need to rebalance
the parentheses a bit.  Let's rewrite this quickly to `(extract ∘ extend' f) wa
= f wa`, and now we can peel off the `wa` on both sides: `extract ∘ extend' f =
f` is what we're left with!

So, what can we say about how to choose our binary operator `⊕`?

```lean4
from lid:  extract ∘ extend' f       = f
           extract ⊕         f       = f

from rid:  f       ∘ extend' extract = f
           f       ⊕         extract = f
```

We've done it!  The implementation of `⊕` must be `fun f g => f ∘ extend' g`,
and just like how `id` is the neutral element for composition, `extract` is the
neutral element for `⊕`.  

::: margin-warning
It would have been a mistake to write this as `⊕ : (w α → β) → (w α → β)`
because each argument's `α` and `β` are _different type variables_, so we have
to make sure they have globally-unique names.  Ask me how many times I got this
wrong in early drafts of this post!
:::
It also has an interesting type: The two functions `f` and `g`, and the
operator's return type are all shaped like the context-aware function signature
`(w ? → ?)`, of course.  So, we can type the arguments as generally as
possible: `⊕ : (w α → β) → (w γ → δ) → (w ε → ζ)`.

Next, `extend' g` produces a function `w γ → w δ`, which you can see by
partially applying `extend`'s _second_ argument.  So what about the whole final
expression `f ∘ extend' g`?  `f : (w α → β)` on the left side of the composition,
`extend' g : w γ → w δ` on the right, finally producing a `(w ε → ζ)`: 

```
      f        ∘      extend' g
: (w α → β)    ∘     (w γ → w δ) -> (w ε → ζ)
```

For function composition to typecheck, the return type of the first function
argument must be the input type of the second, and the return type is entirely
defined by the input arguments' types. 

So this lets us solve for a bunch of shared type variables: `β`, the inner
function argument, is actually `w γ`; `ε` is `α`, and `ζ` is `δ`!

```
    f        ∘      extend' g
: (w α → β)    ∘     (w γ → w δ) -> (w ε → ζ)
     ^   ^---β = w γ----^     ^--ζ = δ-^---^
     \-------------- ε = α -----------/
```

So, what our type appears to be is `⊕ : (w α → γ) → (w γ → δ) → (w α → δ)`.
With a bit of type variable renaming and argument rearranging, we can write it
down:

{% lean "Examples/Ltl7b.lean", "coKleisli_v0" %}

After all that, the type tells us what might have been hard to read from the
function body: it lets us _compose_ two comonadic "context-to-value" functions.

::: margin-note
We took the long way around but I love that with a bit of diligence and faith
we really can reconstruct some important structures.
:::
This whole time, we've been manipulating "comonad-consuming, value-producing"
functions shaped like `(w α → β)`.  The proper name for this kind of function
is a [CoKleisli
arrow](https://hackage.haskell.org/package/comonad-3.1/docs/Control-Comonad.html#t:Cokleisli) (and, looking at its equivalent for `Monad`, you might be able
to guess what kind of function a "Kleisli arrow" might be).  What we've done is
built a way to _compose_ coKleisli arrows, from first principles.  (By
convention, we will start using `=<=` as our operator.)

### What does a coKleisli arrow mean for `Signal`?

For `Signal`, a coKleisli arrow has type `Signal α → β`.  This function is a
_signal observer_: it can inspect a `Signal` (possibly at more than its current
value), and "summarize" those `α` values into a single `β`.

Under the hood: `extend' f : Signal α → Signal β` produces a way to produce
that summarized `β` value at every time step.  Now, another observer `g :
Signal β → γ` can observe _that_ resulting signal, and create its own
"summary".

## Proving that our coKleisli-oriented formulation is correct

Secret admission time: I was a terrible math student in grade school, and the
fear that I may have made a mistake in the past 400 lines of text weights
heavily on me.  This is partially why I love programming in Lean so much: it
helps me be confident in my thinking.  (Just like how types help me be
confident in my software design!)

And if our thinking is correct, we should be able to prove that our original
laws, without `=<=`, are identical to the ones with `=<=`.  Those would be
three theorems, each stating equivalence between the old and new laws, to
prove, and then we can consider ourselves secure.

Here're the equivalences we used in the previous section:

```lean4
theorem lid_equiv [Comonad w] (f : w α → β) (wa: w α):
    (extract =<= f) wa = f wa ↔
    extract (extend wa f) = f wa := by rfl

theorem rid_equiv [Comonad w] (f : w α → β) (wa : w α) :
    (f =<= extract) wa = f wa ↔
    f (extend wa extract) = f wa := by rfl
```

::: margin-note
Full associativity proof for Patreon subscribers?  Would you subscribe to a
Lean programming Patreon??  Should I port this blog to Substack and turn on
payments??? Let me know.
:::
The third proof would be about associativity.  I'll admit, though, that proving
associativity is actually pretty gnarly, so instead I'll subtitute the
so-called _fusion law_, which says that two successive operations can be
combined into one.  You could make use of the fusion law as a lemma in the
proper associativity proof if you were so inclined.

```lean4
theorem fusion [Comonad w]
    (f : w α → β)
    (g : w β → γ)
  : extend' g ∘ extend' f = extend' (g =<= f) := by sorry
```

## Proving that (non-refined) `Signals` are comonads

OK, Let's instantiate `FRP.Signal` (that is, our non-dependent `Signal`) as a
`Comonad`.  We'll begin with the function implementations: `extract` is just
literally `now`, and we can define `extend` in terms of `drop`, which is our
`duplicate`:

```lean4
instance : Comonad Signal where
  extract := now
  extend cm f := f <$> (drop cm)

Fields missing: `lid`, `rid`, `assoc`
```

::: margin-note
While I endeavour to write all these posts on my own, I admit that an LLM is a
great way to have a fuzzy search engine for the Lean documentation.
:::
Three annoying gotchas about discharging `lid`, `rid`, and `assoc`, that I
admit took me forever to figure out, all involving function application inside
the proof goal:

### left identity proof: `simp` may not match partial applications

The left identity, as you recall, says `extract (extend wa f) = f wa`. Here's
the proof state for left identity after we `intro` all our definitions:

```lean4
  lid := by intro α sig β f;

1 goal
α : Type
sig : Signal α
β : Type
f : Signal α → β
⊢ now (f <$> drop sig) = f sig
```

Clearly the thing to do is unfold some definitions (`now`, `drop`, `<$>`) to
get to a point where we can simplify our proof.  If we `unfold drop` as the
next tactic, the goal makes progress: the call to `drop sig` gets replaced
with the function definition, just as we'd expect.

```diff-lean4
- lid := by intro α sig β f; 
+ lid := by intro α sig β f; unfold drop

 1 goal
 α : Type
 sig : Signal α
 β : Type
 f : Signal α → β
- ⊢ now (f <$> drop sig) = f sig
+ ⊢ now (f <$> fun n n' => sig (n + n')) = f sig
```

For definition unfolding we've been using `unfold foo` and `simp [foo]`
interchangeably. `unfold drop` performs _delta conversion_ on the `drop`
identifier, replacing `drop sig` with `(fun s => fun n n' => s (n + n')) sig`
wherever the identifier appears.  Then, beta reduction can proceed naturally,
producing `fun n n' => sig (n + n')` as we see in the goal.

But, `simp [drop]` yields a `'simp' made no progress` error and the goal
remains unchanged.  My mental model was that `simp [drop]` was sugar for
`unfold drop; simp`, but clearly not.  

::: margin-note
Since you can think of `simp` as holding a set of possible simplifications, the
order that one lists the additional steps within the brackets doesn't in fact
matter.
:::
What it _actually_ does is add `drop s n n' = s (n + n')` as a possible
simplification step, which the tactic will use internally to try and pare down
the goal.  But, we're only partially-evaluating `drop sig`, so the rewrite
fails without concrete `n` and `n'` arguments, and so `simp` leaves us stuck.

So, here's my complete implementation of the `lid` proof, which uses `unfold`
for `drop` but `simp` elsewhere, and concludes with simplifying a `0 + n`
subexpression:

```lean4
  lid := by intro α sig β f; unfold drop; simp [now, Functor.map, Nat.zero_add]
```

### right identity proof: point-free equality proofs need `funext`

Okay, what about the _right identity_?  We are meant to prove `now <$> drop sig
= sig`.  Since `sig` is a `Signal`, which is implemented in terms of a
function, we musn't forget to use _functional extensionality_ in order to turn
a "prove functions equal" proof into a "for all inputs to the functions, their
outputs are equal" one.

So, so far we have:

```lean4
  rid := by intros α sig; funext t

1 goal
α : Type
sig : Signal α
t : Time
⊢ (now <$> drop sig) t = sig t
```

As before, we have a partial evaluation of `drop` in the goal, so at a first
glance one might think we would be stuck in the same way as before.  However!
Take a look at some intermediary simplifications:

* If we simplify away the `<$>`, `(now <$> drop sig) t` becomes `now (drop sig t)`;
* If we simplify `now`, `now, (drop sig t)` becomes `drop sig t 0`.

This proof can simplify down to a call to `drop` that _isn't_ a partial application!
So, if we simplify `drop`, we're left with `sig (t + 0) = sig t`, which a another
theorem about the `Nat`s will discharge.

```lean4
  rid := by intros α sig; funext t; simp [now, Functor.map, drop, Nat.add_zero]
```

### associativity proof: `rw` pattern matching doesn't work on bound variables

Okay, the final one: `extend (extend wa f) g = extend wa (fun wa' => g (extend
wa' f))`.  

* To use the `rw` tactic, which consumes an equality theorem and rewrites one
side of the equation with another, all variables in the rewrite need to be _free_
and not bound as function arguments.

## Bridging refinements with indexed (co-)monads

Let's put aside `Functor` for the moment and think about monadic stateful
programs, like we did at the start of the series.  Here's how I might implement
a plain old monad typeclass:

To make a valid instance of this `Monad`, we need to supply the implementations
of `pure` and `bind`, as well as proofs that the monad laws hold.  Here's how
we might do this for a datatype that looks an awfully lot like `Maybe a`:

{% lean "LtlFrp/Structures.lean", "monad_ex" %}

Monads are all about encoding a piece of computation, just like our signal
transformers that we defined in terms of `<$$>`, so when it comes to what
_indices_ we might expect an indexed Monad to have, well, a natural choice
might be to have two: one for the `pre`condition that must hold before the
computation takes place, and the `post`condition for what must hold afterwards.
