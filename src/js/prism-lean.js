// Lean 4 syntax highlighting for Prism.js
(function (Prism) {
  Prism.languages.lean = {
    'comment': [
      {
        // Doc comments /-- ... -/ must precede ordinary block comments.
        pattern: /\/--[\s\S]*?-\//,
        greedy: true,
        alias: 'doc-comment'
      },
      {
        // Block comments /- ... -/
        pattern: /\/-[\s\S]*?-\//,
        greedy: true
      },
      {
        // Line comments --
        pattern: /--.*$/m,
        greedy: true
      }
    ],
    'string': {
      pattern: /"(?:[^"\\]|\\.)*"/,
      greedy: true
    },
    'char': {
      pattern: /'(?:[^'\\]|\\.)'/,
      greedy: true
    },

    // Attributes must be recognized before their contents (for example,
    // `simp`) can be tokenized independently.
    'attribute': /@\[[^\]]*\]|#\[[^\]]*\]/,

    // Keywords and important constructs
    'keyword': /\b(?:def|theorem|lemma|example|axiom|inductive|structure|class|instance|deriving|extends|where|variable|universe|opaque|abbrev|open|import|export|namespace|section|end|mutual|partial|unsafe|protected|private|noncomputable|macro|syntax|notation|infix|infixl|infixr|prefix|postfix|if|then|else|match|with|do|let|in|have|show|suffices|from|fun|λ|by|calc|at|nomatch)\b/,

    // Tactics (commonly used in proofs)
    'builtin': {
      // Tactic names can also be ordinary declaration names. Do not classify
      // the final component of a qualified name such as `RSignal.split` as a
      // tactic merely because an unqualified tactic has the same spelling.
      pattern: /(^|[^.\w'])\b(?:intro|intros|apply|exact|refine|rfl|simp|simp_all|rw|rewrite|induction|cases|split|constructor|left|right|exists|use|assumption|contradiction|sorry|admit|done|trivial|ring|omega|lia|linarith|norm_num|decide|unfold|conv|repeat|try|all_goals|any_goals|focus|skip)\b/,
      lookbehind: true
    },

    // Types and type-related keywords
    'class-name': [
      {
        pattern: /\b(?:Type|Prop|Sort|Nat|Int|String|Char|Bool|List|Array|Option|Sum|Prod|Unit|Empty|True|False|Eq|Ne|And|Or|Not|Exists|Forall)\b/,
        alias: 'type'
      },
      {
        // Capitalized identifiers (likely types/constructors)
        pattern: /\b[A-Z][a-zA-Z0-9_']*/,
        alias: 'type'
      }
    ],

    // Lean does not lexically distinguish functions, projections, and other
    // declarations. A lowercase final component is nevertheless a useful
    // approximation for qualified calls such as `Float.abs` and
    // `RSignal.split`. This rule follows the type/namespace rules but must
    // precede punctuation so that it can still see the leading dot.
    'function': {
      pattern: /(\.)[a-z_][a-zA-Z0-9_']*(?![a-zA-Z0-9_'])/,
      lookbehind: true
    },

    // Boolean and special values
    'boolean': /\b(?:true|false|none|some)\b/,

    // Numbers
    'number': /\b(?:0x[0-9a-fA-F]+|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\b/,

    // Operators
    'operator': /[+\-*\/%=<>!&|^~:]+|\.{2,3}|@\[|#\[|\||→|←|↔|∀|∃|λ|≠|≤|≥|∧|∨|¬|⊢|⊨/,

    // Punctuation
    'punctuation': /[{}[\]();,.:]/
  };

  // Alias
  Prism.languages.lean4 = Prism.languages.lean;
}(Prism));
