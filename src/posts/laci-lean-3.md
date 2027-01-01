---
layout: post.njk
title: "LACI in Lean: A Purely-Functional REPL"
date: 2027-01-04
tags: [post, lean, laci]
series: Notes on `Logic and Computation Interwined` in Lean
series_title: "An impure layer to the pure proof assistant"
inlineCodeLang: lean4
draft: true
---

Welcome back and happy new year!  We're off to the races in working through
Logic and Computation Intertwined in Lean: in the first post, we represented
the Proust language and its typing judgements in Lean; in the previous post, we
verified that our implementation reflects the STLC typing judgements; this
time, we'll give users a way to actually interact with the verified
implementation through a functional proof assistant.

::: margin-note
Prabhakar mentions in the text that there were a long tail of bugs in the REPL
around state juggling.  Fair enough!  There's a lot going on there.
:::
If I had one quibble with the original LACI it's that there's a lot of mutation
and impurity in the proof assistant REPL layer.  It hardly matters because it's
not what the series is about, but its imperative-ness does feel a bit gnarly.

# A purer Racket REPL layer

Recall that the original LACI REPL looks something like:

```racket
(define current-expr #f)
(define goal-table (make-hash))
(define hole-ctr 0)

(define (use-hole-ctr)
  (begin0 hole-ctr
    (set! hole-ctr (add1 hole-ctr))))

;; `(0, 1, 2)
(list (use-hole-ctr)
      (use-hole-ctr)
      (use-hole-ctr)))

;; 3
(hole-ctr)
```

Of course, this involves non-local mutation, which, irrespective of language,
makes me ever so slightly itchy.  Let's see what we can do to make this better.

## A first attempt: Racket's `parameter`s

::: margin-note
And despite all this I've never written a line of Emacs Lisp???
:::
I'm very far from a Lisp expert, though I did certainly enjoy nesting an
s-expression or two in my youth.  One of my most disgusting PL opinions is that
dynamic scoping is occasionally a very useful thing: In Racket,
[parameters](https://docs.racket-lang.org/reference/parameters.html) are
essentially _dynamically-scoped variables with lexically-scoped names_.

```racket
(define current-expr (make-parameter #f))
(define goal-table (make-parameter (hash)))
(define hole-ctr (make-parameter 0))

(define (use-hole-ctr)
  (begin0 (hole-ctr)
          (hole-ctr (add1 (hole-ctr)))))

;; `(0, 1, 2)
(parameterize ([hole-ctr 0])
  (list (use-hole-ctr)
        (use-hole-ctr)
        (use-hole-ctr)))
;; 0
(hole-ctr)
```

::: margin-note
If you're monadically-inclined, you might be like me in that this reminds me of
`Reader`.
:::
Here, the scope of `hole-ctr/0` is determined not from where it's defined, as
with lexical scoping, but where it's called, including bindings established
farther up the call stack.  This dynamism is problematicd
