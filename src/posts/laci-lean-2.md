---
layout: post.njk
title: "Revisiting `Logic and Computation Intertwined` in Lean"
date: 2026-12-30
tags: [post, lean, laci]
series: Notes on `Logic and Computation Interwined` in Lean
series_title: "Verifying LACI's verifiers"
inlineCodeLang: lean4
draft: true
---

# Proving our checker and synthesizer correct

OK! Time to prove that `typeCheck` and `typeSynth` is correct according to our
inference rules.  Let's prove checking correct:

```lean4
theorem typeCheck_correct : ∀ Γ e T,
  typeCheck Γ e T = .ok () ↔ Checks Γ e T := by
    sorry

1 goal
⊢ ∀ (Γ : Context) (e : Expr) (T : Typ), typeCheck Γ e T = Except.ok () ↔ Checks Γ e T
```

## A design recipe for proofs of `Checks` and `Synths`

We said earlier that, since they're inductively-defined propositions, you can
think of `Checks` and `Synths` almost like algebraic datatypes.  This means if
we want to try to prove a `Checks` or `Synths` proposition, we have a
HtDP-style template to scaffold out what cases we need to handle!

```lean4
mutual
  theorem some_check_theorem (h : Checks Γ e T) :=
    match h with
    | .ArrowIntro hb => sorry -- TODO
    | .Turn hs eq    => sorry -- TODO

  theorem some_synth_theorem (h : Synths Γ e T) :=
    match h with
    | .Var lookup      => sorry --TODO
    | .ArrowElim hf ha => sorry --TODO
    | .Ann he          => sorry --TODO
end
```

Let's do the same thing as before: 
We're really proving two theorems in one here: the forward direction of the iff
is our soundness proof, and the reverse direction is completeness.

```diff-lean4
 theorem typeCheck_correct : ∀ Γ e T,
   typeCheck Γ e T = .ok () ↔ Checks Γ e T := by
-    sorry
+    intros Γ e T ; constructor
+    case mp => -- soundness
+      sorry
+    case mpr => -- completeness
+      sorry

2 goals
case mp
Γ : Context
e : Expr
T : Typ
⊢ typeCheck Γ e T = Except.ok () → Checks Γ e T
case mpr
Γ : Context
e : Expr
T : Typ
⊢ Checks Γ e T → typeCheck Γ e T = Except.ok ()
```
