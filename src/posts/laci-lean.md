---
layout: post.njk
title: "Revisiting `Logic and Computation Intertwined` in Lean"
date: 2026-12-26
tags: [post, lean, laci]
series: Notes on `Logic and Computation Interwined` in Lean
series_title: "The Propositional Calculus"
inlineCodeLang: lean4
---

While stuck at the airport through some interminable holiday flight delays I
passed the time by working through part of Prabhakar Ragde's superb [Logic and
Computation Intertwined](https://cs.uwaterloo.ca/~plragde/flaneries/LACI/).
Depending on your point of view it's either a mini-textbook or a maxi-blog
series which begins where readers build a simple proof assistant in Racket.  I
personally learn best with a bottom-up curriculum and I got a lot out of the
series when I first read it a few years ago.

I spent _many years_ in my 20s as a smug Lisp enjoyer, but in the intervening
decades I've caught the dependent typing bug.  And why not?  Proof assistants
and dependent types have, inexplicably, blown up in 2026 - if you'd asked me a
year ago I would not have guessed that there'd be [popsci
books](https://www.quantabooks.org/books/the-proof-in-the-code/) on the topic
that
[normies](https://www.wsj.com/arts-culture/books/the-10-best-books-of-2026-e82459b7)
would consider one of the best books of the year.  

::: margin-note
Frankly, it's also kind of nice to write programs outside DrRacket, where
seeemingly no matter how fast my computer is, it starts to lag if I type faster
than 20wpm.
:::
So, stuck at the gate, waiting for an inbound flight from Saskatchewan to,
perhaps, finally arrive, I thought it'd be fun to follow along with the series
but to do it my way, in Lean instead of Racket.  Even putting aside the fact
that types help you understand the code you're writing, I think it's super
valuable to have a proof assistant beside you while implementing tricky things,
like, well, a proof assistant!

These are the notes I took along the way, working through the textbook while
falling down Lean rabbit holes; if you're working through the series now, or
have read it in the past it but want a different angle, maybe it'll be useful
for you.  

::: note
Either way, I'll assume you're either familiar with the contents of LACI
specifically, or are enough of a Curry-Howard enjoyer to be able to fill in the
blanks as we go.  Concretely, that means having met a few inference rules and
typing judgements in your travels, and ideally "bidirectional type checking"
isn't a term that will have you running for the hills.
:::

# Getting our feet wet: translating Racket to plain old Lean

Proust is LACI's miniature proof assistant language.  In the original text it's
a _deep embedding_ within Racket's host language.  This means each expression
is represented as its own distinct Racket datatype: one for lambda expressions,
one for function application expressions, one for variables, and so on.

Here's my faithful implementation of the Racket data definition for Proust's
`Expr`: It's basically exactly what you expect from the syntax for the untyped
lambda calculus, with an `Ann` annotation data constructor to ascribe a type to
a term.  (We won't need `Ann` very much in this post; that'll come later.)

::: margin-note
The `BEq` typeclass implements boolean equality (`==`), as you'd expect; LawfulBEq
extends `==` to propositional equality `=` so we can use equality in proofs.
:::
```lean4
inductive Typ where
  | Atom (v: String)
  | Arrow (dom rng : Typ)
deriving BEq, LawfulBEq

inductive Expr where
  | Var (v: String)
  | Lam (x : String) (body : Expr)
  | App (f a : Expr)
  | Ann (e: Expr) (t: Typ)
deriving BEq, LawfulBEq

abbrev Context := List (String × Typ)
```

One quick quality of life improvement: let's add a coersion from `String` to
`Expr.Var` to simplify writing down AST values.  This tells Lean that whenever
it has a `String` in a place where it expects an `Expr` or a `Typ`, it can use
`Expr.Var` and `Typ.Atom` respectively.

```lean4
instance : Coe String Expr := ⟨Expr.Var⟩
instance : Coe String Typ := ⟨Typ.Atom⟩
```

Let's not go too far without being able to pretty-print these datatypes: Again,
just a mechanical translation from Racket to Lean.  

```lean4
def Expr.pp : Expr → String
    | .Var v => s!"{v}"
    | .Lam x b => s!"λ{x} => {b.pp}"
    | .App f a => s!"{f.pp} {a.pp}"
    | .Ann e t => s!"({e.pp} : {t.pp})"
instance : ToString Expr where toString := Expr.pp

def Typ.pp : Typ → String
  | Atom v => s!"{v}"
  | Arrow a b => s!"{a.pp} -> {b.pp}"
instance : ToString Typ where toString := Typ.pp
```

So far so good!  `Expr.Lam "x" (.Lam "y" "x"))` prints as `λx => λy => x`
and `Typ.Arrow "X" "Y"` as `X -> Y`.  Nothing special here yet.
Since we're no longer operating in the world of s-expressions, we'll have to
think pretty carefully about parentheization and order-of-operations, but for
the moment this is good enough.

<!--
Before we go any further, though: Strongly-typed language enjoyers will always
be on the lookout for values of some type that shouldn't actually be
representable, and something that's great about dependent types is we can push
the type system to statically reject those invalid values. I can see a few
"nominally valid but actually invalid" states already.
-->

# Can you trust your friends?

So far we haven't done anything we couldn't have also written in a more
pedestrian language like OCaml.  What can we do with these datatypes in Lean
that we couldn't in OCaml (or Haskell (or SML (or Scala (or ...))))?  

We can write theorems about them!

In particular: In LACI, we took the inference rules for the [simply-typed
lambda
calculus](https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html) to
specify how our prover has to behave.  It's that specification that we can
formalise in Lean!

::: margin-note
We call propositions shaped like `Γ |- ...` _typing judgements_, and you
can read them aloud as "The context gamma proves ..."
:::
Look at the rules for type checking (where the conclusion of the rule looks
like `Γ |- e ⇐ t`) or type synthesis (concluding with `Γ |- e ⇒ t`).  For
checking, we have the implication introduction rule (`Lam`) and the mysterious
`Turn` rule.  For synthesis, we have rules for `Var`, implication elimination
(`App`), and `Ann`.

## Translating the STLC inference rules into Lean

Ultimately, we're going to encode inference rules as Lean `Prop`s so we can
write proofs that involve them -- in particular, a particular kind of `Prop`
called an _inductively-defined proposition_.  These are `Prop`s that are like
algebraic datatypes: they have a finite set of constructors, you can pattern
match on those constructors, and Lean generates recursors so you can do
structural induction/recursion over them.  But, like any old `Prop`, the proofs
are erased at compile-time, so they don't have a runtime representation like an
ordinary ADT would.

The idea's this: by the inference rules in LACI, a judgement `Γ |- e ⇐ t` can
only be proved by either implication introduction or `Turn`. Similarly, proving
a `Γ |- e ⇒ t` judgement must use either `Var`, `Ann`, or implication
elimination.  This means there are only two ways to construct a "proof of type
checkability" and three for a "proof of type synthability": those will be
our constructors.

::: margin-note
`mutual` allows for mutually-recursive definitions, like OCaml's `and`.  We'll
need `Checks` and `Synths` to reference each other, because some inference
rules for type-checking refer to type synthesis and vice versa.  The `Turn`
rule is an example of this; you should try and find one or two others.
:::
```lean4
mutual
  inductive Checks : Context → Expr → Typ → Prop where
    | ArrowIntro : sorry -- TODO
    | Turn : sorry -- TODO

  inductive Synths : Context → Expr → Typ → Prop where
    | Var : sorry -- TODO
    | ArrowElim : sorry -- TODO
    | Ann : sorry -- TODO
end
```

Before proceeding, you should try your hand at filling in one or two inference
rules.  `Turn` (without the explicit `T == T'` antecedent, which we get from 
mixing in the LawfulBEq typeclass) is a pretty simple one.

## What's true about any of this, anyway?

Remember our friends `type-check` and `type-synth`?  These are the functions
that ought to behave according to the inference rules we're given.  Of course,
in Racket, all we could do was write the implementation, experiment with some
unit tests, and hope theory and practice align:

```lean4
def typeCheck (Γ: Context) (e: Expr) (t: Typ) : Except String Unit := 
  sorry -- TODO

def typeSynth (Γ: Context) (e: Expr) : Except String Typ := 
  sorry -- TODO
```

Here's kind of an amazing fact about the type system we're working in here:

* it's a type system that's _sound_: if our checking and synthesis
  algorithms succeed, then there's a formal derivation from our inference
  rules that justifies it succeeding.  In other words, our implementation
  never accepts a program that would have been rejected by the theory.
* it's a type system that's _complete_: if a formal derivation exists using
  our inference rules, then our checking and synthesis algorithms will succeed.
  In other words, if we start with a program that satisfies the type theory,
  our implementation will accept it.

Bridging the world of what the type checker does at runtime and what the STLC
inference rules say it ought to do is incredibly slick, except for the fact
that we haven't ported the type checker nor the inference rules to Lean yet!

::: margin-note
And by using the contrapositive you can say the equivalent things about when
the implementation algorithms fail with an error.
:::
```lean4
theorem typeCheck_correct :
  typeCheck Γ e T = .ok () ↔ Checks Γ e T := by sorry

theorem typeSynth_correct :
  typeSynth Γ e = .ok T ↔ Synths Γ e T := by sorry
```

_By the end of this post, we'll have enough mechanism to be able to discharge
these proofs._

# Parsing Proust from Lean terms

First, though, let's take a little detour into Lean's macro system, to be
able to write expressions, types, and inference rules a bit more nicely than
by constructing raw syntax trees ourselves.

:::margin-note
You gotta hand it to the parens-enjoyers, though: Homoiconicity FTW.
:::
Any Racketeer will tell you that their killer feature is their hygenic macro
system, and implementing Proust's language as quasi-quoted sexprs is a flex
that you can only really fully do in a Lisplike.  

But!  Lean's macro system can get us pretty close.  Adapting the [arithmetic
language](https://seasawher.github.io/lean4-metaprogramming-book/main/06_macros.html)
example from the Lean 4 Metaprogramming Book, as well as cobbling together some
lessons from [older posts of mine](/posts/lean-ltl-6), we can write down some
new Lean syntax and associate it with expressions over `Expr` and `Typ`:

## Defining new syntax

Any PL person will tell that programming languages just boil down to two problems:
nailing down syntax, and nailing down semantics.  Syntax first:

Our goal is going to be able to ultimately write Lean syntax of the form, say,
`λ x => λ y => x : A -> B -> A` and have it parse into the appropriate AST, just like
we got in LACI's `parse-expr` and `parse-type` functions.  We'll begin by defining
a new `proust` syntax category, and simply writing out `syntax` directives for each
constructor:

::: margin-note
Lean's [Pratt
parser](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Defining-New-Syntax/)
sometimes needs to be told order of operations to know how to bind potentially
ambiguous expressions; a larger precendence number binds more tightly.  `App`'s
second argument binding tighter than its first is how we get
left-associativity.
:::
```lean4
-- Terms
declare_syntax_cat proust
declare_syntax_cat proust_ty

syntax ident : proust -- Var
syntax:10 "λ" ident "=>" proust:10 : proust -- Lam
syntax:70 proust:70 proust:71 : proust -- App
syntax:5 proust:6 ":" proust_ty:10 : proust -- Ann
syntax "[p|" proust "]" : term

-- Types
syntax ident : proust_ty -- Var
syntax proust_ty "=>" proust_ty : proust_ty -- Arrow
syntax "[pt|" proust_ty "]" : term
```

A trick from the metaprogramming book to solve any fears of adding ambiguous
"productions" to the "lean grammar" is for us to wrap everything in a `[p|
...]` enclosing expression and `[pt| ...` for types, which should parse out to
a proper Lean term.

If you're an OCaml enjoyer, this would be kind of like inventing a `[%p ...]` PPX.

## Defining new semantics

We can get as far as parsing, say, `#eval [p| λx => λy => x]`, but Lean doesn't
yet know what term this should evaluate to.  A`macro_rules` directive solves
this:

::: margin-note
Backtick is the quasi-quotation operator, as you might expect.  `$` unquotes;
`$$` will be useful in a few pages when we need to, inside a macro, _escape_ an
unquotation. Ask me how many times I got theses wrong!
:::
```lean4
macro_rules
  | `([p| $x:ident]) => ... -- Var
  | `([p| λ $x => $b]) => ... -- Lam
  | `([p| $f $a]) => ... -- App
  | `([p| $e : $t]) =>  -- Ann

macro_rules
  | `([pt| $x:ident]) => -- Atom
  | `([pt| $a → $b]) => -- Arrow
```

Filling in each match pattern is pretty straightforward, with one wrinkle:
we're representing `Var`s and `Lam`'s arguments as strings, so we have to get
the string form of the raw Lean identifier we're processing inside the syntax
transformer with `x.getId.toString`, which we then _quote_ so it gets evaluated
at macro expansion time.

```diff-lean4
macro_rules
  | `([p| $x:ident]) =>
+   `(Expr.Var $(Lean.quote x.getId.toString))
  | `([p| λ $x => $b]) =>
+   `(Expr.Lam
+      $(Lean.quote x.getId.toString)
+      [p| $b])
  | `([p| $f $a]) =>
+   `(Expr.App [p| $f] [p| $a])
  | `([p| $e : $t]) =>
+   `(Expr.Ann [p| $e] [pt| $t])

macro_rules
  | `([pt| $x:ident]) =>
+   `(Typ.Atom $(Lean.quote x.getId.toString))
  | `([pt| $a → $b]) =>
+   `(Typ.Arrow [pt| $a] [pt| $b])

```

::: margin-warning
Don't ask how much time I spent fiddling with this before realizing I needed
`[p| ...` to also appear in the right-hand side of the match arms in order for
macro expansion to happen recursively.  Any Racket enjoyer would be quick to
point out that "this is just how `syntax-rules ()` works, ya dummy!"
:::
And as we'd hope, `#eval [p| λx => λy => x : A => B => A]` produces `(λx => λy
=> x : A => B => A)`.  Great!

::: note
Before proceeding: convince yourself that this grammar actually can't express
nested expressions or types, so `f (g x)` or `A -> (A -> B) -> B` won't parse.
If you're following along, add those productions to the grammar; that'll involve
handling syntax of the form `[p| ($e:proust)])` and `([pt| ($t:proust_ty)])`.
:::

## Antiquoting in the metalanguage: quoting in and dropping out

Here's a subtle thing that took me forever to wrap my head around: let's
suppose we're writing a `Lam` where we've got an `x: String` for the binder
name and `t : Expr` for the lambda's body.  Pause and ponder: will the following
expression evaluate to what we want?

```lean4
#eval
  let x := "foo"
  let t := Expr.Var "bar"
  [p| λ x => t]
```

Annoying, this produces `λ x => t`, not `λ foo => bar`!  In the Racket grammar
we'd have unquoted `x` and `t` to allow the AST subtrees to be passed through
without difficulty.  A few more macro rules can help with this on our end:

::: margin-note
Have you ever needed to write `m4` scripts in anger?  This looks like every `m4`
script I've tried and failed to understand.
:::
```lean4
macro_rules
...
  | `([p| $$($e)]) => pure e
  | `([p| λ $$($x) => $b]) =>
    `(Expr.Lam $x [p| $b])
...

#eval
  let x := "foo"
  let t := "bar"
  -- x' and t' unbound in the host language!
  ([p| λ x' => t'], [p| λ $(x) => $(t)])
```

Here we're exposing `$` in the "macro language" to allow unquoting both Proust
expressions and lambda binders.  Now, our `#eval`ed expression supports referring
`x`s and `t`s that are already in scope.  It might not be obvious why we need this
just yet, but we'll make use of it in the next section.

::: note
The fact that we have to lift `e` into an applicative functor suggests that Lean
constructs syntax monadically.  Hmm, something to keep in mind for when we build
our REPL loop next time...
:::

# Typing judgements and escape from hygiene

Morally, all we ought to need in order to write Lean expressions
that look like typing judgements is a new piece of notation:

```lean4
macro:70 Γ:term:71 " ⊢ " e:term:71 " ⇐ " t:term:71 : term =>
  `(Checks $Γ $e $t)
macro:70 Γ:term:71 " ⊢ " e:term:71 " ⇒ " t:term:71 : term =>
  `(Synths $Γ $e $t)
```

Unfortunately, though, we're caught in the Gordian knot of declaration order:
we can't place this directive before our inductively-defined propositions
because `Checks` and `Synths` haven't been defined yet; if we place them after,
then we can't use the notation in their definitions!  This is a downside of
having a hygenic macro system: unlike a dark-ages preprocessor, Lean wants to
be able to know whence `Checks` and `Synths` is defined even at
"macro-definition time".

::: margin-warning
Insert your own joke about how functional programmers have always escaped from
hygiene at your peril.
:::
As a mostly-reformed C programmer this is displeasing to me.  I want to push
looking up where those identifiers are defined to "macro-_expansion_ time!"
For that, the macro needs to construct a new identifier syntax node, which
we do with `Lean.mkIdent`, and splice it into the macro's quotation, so that
`Checks` and `Synths` are resolved at use sites (like during defining `Checks`
and `Synths` themselves!):

```diff-lean4
 macro:70 Γ:term:71 " ⊢ " e:term:71 " ⇐ " t:term:71 : term =>
-   `(Checks $Γ $e $t)
+   `($(Lean.mkIdent `Checks) $Γ $e $t)
 macro:70 Γ:term:71 " ⊢ " e:term:71 " ⇒ " t:term:71 : term =>
-   `(Synths $Γ $e $t)
+   `($(Lean.mkIdent `Synths) $Γ $e $t)
```

OK, this now gives us the means to just mechanically translate the syntax
from LACI's inference rules into our inductively-defined props!  I think
this gets us pretty close, at least in spirit, to the Racket original.

```lean4
mutual
  inductive Checks : Context → Expr → Typ → Prop where
    | ArrowIntro:
      ((x, T) :: Γ) ⊢ t ⇐ W →
      Γ ⊢ [p| λ $(x) => $(t)] ⇐ [pt| $(T) → $(W)]
    | Turn :
      Γ ⊢ e ⇒ T →
      Γ ⊢ e ⇐ T

  inductive Synths : Context → Expr → Typ → Prop where
    | Var :
      Γ.lookup x = some T →
      Γ ⊢ (.Var x) ⇒ T
    | ArrowElim :
      Γ ⊢ f ⇒ [pt| $(T) → $(W)] →
      Γ ⊢ a ⇐ T →
      Γ ⊢ [p| $(f) $(a)] ⇒ W
    | Ann :
      Γ ⊢ e ⇐ T →
      Γ ⊢ [p| $(e) : $(T)] ⇒ T
end
```

Notice the conclusion of all the inference rules that refer to terms in their
antecedents.  For instance, in `Ann`, `e` and `T` are previously bound.  This
is why we needed to introduce all that `$$` business!  Otherwise, any proof
of `Ann` terms would have just had fresh `e` and `T`s which were decoupled from
the `e` and `T` in the proof context.

# Implementing Proust's type checker and synthesizer

OK, let's go back to writing the implementation of `typeCheck`
and `typeSynth`.

Here's something that I think is frankly cool as hell about having done the
legwork of writing out `Checks` and `Synths` as we've done before: do you know
about the [How To Design Programs](https://htdp.org/2003-09-26/) first-year CS
curriculum?  One of the best habits it got me into was to, when I'm given a
inductive datatype, think about what how to structurally recurse over it.
Decades later, when learning about recursors and elimination principles in 
dependently typed languages, I went "oh, it's just that concept again!"

A conventional HTDP-style template for `Expr` would look something like this:
it'll show where the natural recursive calls are.

::: margin-note
If you've never seen a HTDP-style template: the idea is that we've scaffolding
out how to operate on each value in each `match` arm: we know we'll want to
recurse on each sub-`Expr` and each `Type` that we see.  The [yada yada
yada](https://metacpan.org/pod/Yada::Yada::Yada) ellipses are unfortunately not
syntactically-valid Lean like they'd be in Racket.
:::
```lean4
def exprFn : Expr → α
  | .Var v   => ... v
  | .Lam x b => ... x ... (exprFn b) ...
  | .App f a => ... (exprFn f) ... (exprFn a) ...
  | .Ann e t => ... (exprFn e) ... (typFun t) ...
```

Now, look at the inference rules we just wrote down: `Checks` is well-defined
for `ArrowIntro` and `Turn`: the former defines what to do when we have a
`Lam`, and `Turn` is like a catch-all that says "well if we can't check this,
try to synthesize a type".  Conversely, `Synths` is only well-defined for
`Var`, `App`, and `Ann`; all other `Expr`s should produce a "can't synth" error.

So, our template might be represented as:

```lean4
mutual
  def typeCheck (Γ: Context) (e: Expr) (t: Typ) : Except String Unit := match e with
    | .Var x   => turn Γ e t
    | .Lam x b => 
      ... (exprFn b) ...
    | .App f a => turn Γ e t
    | .Ann e t => turn Γ e t

  def turn (Γ: Context) (e: Expr) (t: Typ) := sorry -- TODO

  def typeSynth (Γ: Context) (e: Expr) : Except String Typ := match e with
    | .Var v => 
      ... v
    | .App f a => 
      ... (exprFn f) (exprFn a)
    | .Ann e t => 
      ... (exprFn e) (typFun t)
    | _ => .error s!"Can't synth {e.pp} in context {Γ}"
end
```

(Note that I actually chose to write `turn` as a separate helper function. This
means that we should expect to need a theorem that states something about its
correctness, too.)

We can even go further here: `exprFn`, our imaginary recursive call, could
technically be a call to `typeCheck` or `typeSynth`.  And the inference rules
tell us which of the two it'll be!  For instance, look at the rule for implication
elimination, which corresponds to `.App f a` in `typeSynth`.  The antecedents tell us
that we have to synthesize a type for `f`, but we check the type of `a`!  So, we know
where we have to dispatch the recursive calls to.  The only thing that's left is to
fill in all the `...` yada-yada-yadas.

```diff-lean4
mutual
  def typeCheck (Γ: Context) (e: Expr) (t: Typ) : Except String Unit := match e with
    | .Var x   => turn Γ e t
    | .Lam x b => 
-      ... (exprFn b)
+      ... (typeCheck b)
    | .App f a => turn Γ e t
    | .Ann e t => turn Γ e t

  def turn (Γ: Context) (e: Expr) (t: Typ) := sorry -- TODO

  def typeSynth (Γ: Context) (e: Expr) : Except String Typ := match e with
    | .Var v => 
      ... v
    | .App f a => 
-     ... (exprFn f) (exprFn a)
+     ... (typeCheck f) (typeSynth a)
    | .Ann e t => 
-     ... (exprFn e) (typFun t)
+     ... (typeCheck  e)
    | _ => .error s!"Can't synth {e.pp} in context {Γ}"
end
```

::: margin-note
I'm genuinely not sure either!
:::
At this point the STLC inference rules are a pretty precise _program
specification_ for our two functions.  Filling in the `...`s is about as hard
as making sure we read the arrows in the right way, and that we're threading
through the `Except` monad correctly.  Here's my version: what do you
think? Does our implementation match our specification?

::: margin-note
Remember that every function in Lean has to terminate: Typically we prove this
by a _decreases argument_: each time we recurse on an algebraic datatype, it
better be smaller than the value we started with.  Proving that can get hairy
in the presence of mutual recursion like we have here.
`showInferredTerminationBy` is a directive that you can set to help understand
how Lean convinces itself that this is safe: if you enable it you can see that
it's observed that each time we cycle through `typeCheck` -> `turn` ->
`typeSynth` -> `typeCheck`, the `Expr` value has grown smaller.
:::
```lean4
set_option showInferredTerminationBy true in
mutual
  def typeCheck (Γ: Context) (e: Expr) (t: Typ) : Except String Unit := match e with
    | .Lam x b => do
      let .Arrow tt ww := t
        | throw s!"Can't check {e} as {t} in {Γ}"
      typeCheck ((x, tt) :: Γ) b ww
    | other        => turn Γ other t

  def turn (Γ: Context) (e: Expr) (t: Typ) := do
    let t2 <- typeSynth Γ e
    if t == t2 then .ok () else throw s!"Can't check {e} as {t} in {Γ}"

  def typeSynth (Γ: Context) (e: Expr) : Except String Typ := match e with
    | .Var v =>
      match Γ.lookup v with
      | none => .error s!"{v} missing from {Γ}"
      | some t => .ok t
    | .App f a => do
      let .Arrow tt ww <- typeSynth Γ f
        | throw s!"Can't synth {e} in {Γ} (expected fn)"
      typeCheck Γ a tt
      return ww
    | .Ann e t => do
      typeCheck Γ e t
      return t
    | _ => .error s!"Can't synth {e} in context {Γ}"
end
```

# It's almost time to prove!

OK! Next time, we're going to prove that our three functions, `turn`,
`typeCheck` and `typeSynth`, are correct according to our inference rules:

```lean4
theorem typeCheck_correct :
  typeCheck Γ e T = .ok () ↔ Checks Γ e T := by sorry

theorem turn_correct :
  typeSynth Γ e = .ok T ↔ turn Γ e T = .ok ()

theorem typeSynth_correct :
  typeSynth Γ e = .ok T ↔ Synths Γ e T := by sorry
```

We'll then wrap up the final part of LACI's chapter 2: instead of an imperative
proving REPL, we'll write a pure monadic implementation.  Hope to see you then?
