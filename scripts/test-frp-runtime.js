const test = require('node:test');
const assert = require('node:assert/strict');

class FakeElement {
  constructor(tagName) {
    this.tagName = tagName;
    this.children = [];
    this.parentNode = null;
    this.className = '';
    this.attributes = {};
    this.listeners = {};
    this.style = { setProperty: (name, value) => { this.style[name] = value; } };
    this.textContent = '';
    this.classList = {
      add: (...names) => {
        const current = new Set(this.className.split(/\s+/).filter(Boolean));
        for (const name of names) current.add(name);
        this.className = [...current].join(' ');
      },
      contains: name => this.className.split(/\s+/).includes(name),
    };
  }

  appendChild(child) {
    child.parentNode = this;
    this.children.push(child);
    return child;
  }

  replaceWith(replacement) {
    const index = this.parentNode.children.indexOf(this);
    replacement.parentNode = this.parentNode;
    this.parentNode.children[index] = replacement;
    this.parentNode = null;
  }

  addEventListener(type, listener) {
    (this.listeners[type] ||= []).push(listener);
  }

  click() {
    for (const listener of this.listeners.click || []) listener();
  }

  setAttribute(name, value) {
    this.attributes[name] = String(value);
    if (name === 'class') this.className = String(value);
    if (name === 'id') this.id = String(value);
  }
}

function walk(root) {
  return [root, ...root.children.flatMap(walk)];
}

function withClass(root, className) {
  return walk(root).filter(element => element.classList.contains(className));
}

function rowCells(root, label, ticks) {
  const grid = withClass(root, 'frp-timing')[0];
  const labelIndex = grid.children.findIndex(element =>
    element.classList.contains('frp-label') && element.textContent === label);
  assert.notEqual(labelIndex, -1, `row ${label} exists`);
  return grid.children.slice(labelIndex + 1, labelIndex + 1 + ticks);
}

const document = {
  head: new FakeElement('head'),
  createElement: tag => new FakeElement(tag),
  createElementNS: (_namespace, tag) => new FakeElement(tag),
  getElementById(id) {
    return walk(this.head).find(element => element.id === id) || null;
  },
};

const intervals = new Map();
let nextInterval = 1;
global.document = document;
global.window = {};
global.setInterval = (callback, delay) => {
  const id = nextInterval++;
  intervals.set(id, { callback, delay });
  return id;
};
global.clearInterval = id => intervals.delete(id);

require('../src/js/frp/runtime.js');
const FRP = global.window.FRP;

function root() {
  return new FakeElement('div');
}

test('graph evaluation memoizes undefined and lookahead values', () => {
  const undefinedGraph = FRP.graph();
  let undefinedReads = 0;
  const source = undefinedGraph.sig('source', () => {
    undefinedReads++;
    return undefined;
  });
  undefinedGraph.map('copy', value => value, source);
  undefinedGraph.evaluate(4);
  assert.equal(undefinedReads, 4);

  const lookaheadGraph = FRP.graph();
  let lookaheadReads = 0;
  const counted = lookaheadGraph.sig('counted', t => {
    lookaheadReads++;
    return t;
  });
  lookaheadGraph.advance('next', counted, 1);
  lookaheadGraph.evaluate(3);
  assert.equal(lookaheadReads, 4);
});

test('graph evaluation diagnoses same-tick cycles but permits scans', () => {
  const cyclic = FRP.graph();
  cyclic.map('x', value => value, { name: 'x' });
  assert.throws(() => cyclic.evaluate(1), /cyclic evaluation.*x.*t=0/);

  const stateful = FRP.graph();
  stateful.scan('count', value => value + 1, 0);
  assert.deepEqual(stateful.evaluate(5).count, [0, 1, 2, 3, 4]);
});

test('refocus rebases indices and applies structured formatters', () => {
  const container = root();
  const widget = FRP.renderRefocus(container, {
    ticks: 4,
    window: 2,
    input: t => 10 + t,
    initialTick: 1,
    controls: false,
    format: value => ({ text: `v${value}`, className: 'custom-value' }),
  });

  assert.deepEqual(rowCells(container, 'global t+n', 4).map(cell => cell.textContent), ['1', '2', '3', '4']);
  assert.deepEqual(rowCells(container, 'drop 1 s', 4).map(cell => cell.textContent), ['v11', 'v12', 'v13', 'v14']);
  assert.ok(withClass(container, 'custom-value').length > 0);

  widget.setTick(2);
  assert.deepEqual(rowCells(container, 'global t+n', 4).map(cell => cell.textContent), ['2', '3', '4', '5']);
  assert.deepEqual(rowCells(container, 'drop 2 s', 4).map(cell => cell.textContent), ['v12', 'v13', 'v14', 'v15']);
});

test('the shared playback reset stops a running timeline', () => {
  intervals.clear();
  const container = root();
  const widget = FRP.renderExtend(container, { ticks: 4, controls: true, playSpeed: 0 });
  widget.play();
  assert.equal(intervals.size, 1);
  assert.equal([...intervals.values()][0].delay, 0);
  widget.reset();
  assert.equal(intervals.size, 0);
  assert.equal(withClass(container, 'frp-focused')[0].textContent, 0);
});

test('renderTiming honors initialTick with controls', () => {
  const graph = FRP.graph();
  graph.clock('t');
  const container = root();
  FRP.renderTiming(container, graph, { ticks: 5, controls: true, initialTick: 3 });
  assert.equal(withClass(container, 'frp-th').find(cell => cell.classList.contains('frp-focused')).textContent, 3);
});

test('renderGraph uses the same structured formatter contract', () => {
  const graph = FRP.graph();
  graph.clock('t');
  const container = root();
  FRP.renderGraph(container, graph, {
    ticks: 3,
    initialTick: 2,
    format: value => ({ text: `t=${value}`, className: 'structured' }),
  });
  const value = withClass(container, 'frp-gnode-value')[0];
  assert.equal(value.textContent, 't=2');
  assert.ok(value.classList.contains('structured'));
});

test('zero-valued numeric options are not replaced by defaults', () => {
  const container = root();
  FRP.renderDelay(container, { ticks: 3, delay: 0, controls: false, input: t => t + 1 });
  assert.deepEqual(rowCells(container, 'delay 0 s', 3).map(cell => cell.textContent), ['1', '2', '3']);
  assert.equal(withClass(container, 'frp-clamp').length, 0);
});

test('all standalone timing renderers accept structured formatters', () => {
  const format = value => ({ text: String(value), className: 'structured' });
  const cases = [
    [FRP.renderExtend, { ticks: 3, window: 1 }],
    [FRP.renderDuplicate, { ticks: 3, depth: 2 }],
    [FRP.renderExtendFactored, { ticks: 3, depth: 2, window: 1 }],
    [FRP.renderDelay, { ticks: 3, delay: 1 }],
    [FRP.renderNonEmpty, { values: [1, 2, 3] }],
  ];
  for (const [render, options] of cases) {
    const container = root();
    render(container, { ...options, controls: false, format });
    assert.ok(withClass(container, 'structured').length > 0, render.name);
  }
});
