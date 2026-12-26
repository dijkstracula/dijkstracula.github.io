const test = require('node:test');
const assert = require('node:assert/strict');
const Prism = require('prismjs');

global.Prism = Prism;
require('../src/js/prism-lean.js');
require('prismjs/components/prism-diff.js');
require('prismjs/plugins/diff-highlight/prism-diff-highlight.js');

function highlight(source) {
  return Prism.highlight(source, Prism.languages.lean4, 'lean4');
}

test('unqualified tactic names are builtins', () => {
  const html = highlight('split <;> simp');

  assert.match(html, /<span class="token builtin">split<\/span>/);
  assert.match(html, /<span class="token builtin">simp<\/span>/);
});

test('qualified tactic-shaped names are functions', () => {
  for (const source of ['RSignal.split', 'Signal.skip', 'Foo.exact']) {
    const html = highlight(source);

    assert.match(html, /<span class="token function">[a-z]+<\/span>$/);
    assert.doesNotMatch(html, /token builtin/);
  }
});

test('qualified lowercase declarations are functions', () => {
  const html = highlight('FRP.RSignal.collect (Float.abs x)');

  assert.match(html, /<span class="token function">collect<\/span>/);
  assert.match(html, /<span class="token function">abs<\/span>/);
});

test('attributes and doc comments use their specialized tokens', () => {
  const attribute = highlight('@[simp] theorem t : True := by trivial');
  const docComment = highlight('/-- Documentation. -/ def t := 1');

  assert.match(attribute, /^<span class="token attribute">@\[simp\]<\/span>/);
  assert.match(docComment, /^<span class="token comment doc-comment">/);
});

test('the Lean grammar composes with Prism diff highlighting', () => {
  Prism.languages['diff-lean4'] = Prism.languages.diff;

  const html = Prism.highlight(
    '-split\n+RSignal.split s',
    Prism.languages['diff-lean4'],
    'diff-lean4'
  );

  assert.match(html, /token deleted-sign deleted language-lean4/);
  assert.match(html, /token builtin">split<\/span>/);
  assert.match(html, /token inserted-sign inserted language-lean4/);
  assert.match(html, /token function">split<\/span>/);
});
