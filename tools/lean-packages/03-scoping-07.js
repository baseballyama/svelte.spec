#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-03-scoping-07) for the run-time semantics of scopes
 * (sec-scopes-runtime, sec-template-expressions-runtime, sec-assignments-runtime) from the Lean model of
 * SvelteStatic/Pkg03Scoping07*.lean: the command `svelte-model scopes-run`, which runs `run`, the function that the
 * theorems are about, with the generated names of `emit`.
 *
 * A case is written as the components of a program. The abstract syntax and the static facts are those of
 * tools/lean-check/convert.js; `code` translates the JavaScript fragments to the expressions and statements of the
 * model, and refuses anything outside that subset. The model gives the rendered tree after the creation and after
 * each operation (a click of an event handler, in document order), and the logged values.
 *
 * In the model every expression of the template is evaluated again at each update. The cases therefore display only
 * variables whose changes are reactive ($state, each items, snippet parameters, const tags); the others are logged. A
 * const tag gets its new value at the update, so that no case reads one between a change and the update.
 *
 * The modes client and hydrate share the modules of a test, which are evaluated once: a case that logs in a module script
 * or changes its variables does not run in both.
 *
 *   node tools/lean-packages/03-scoping-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse, parseExpressionAt } from 'acorn';
import { convert } from '../lean-check/convert.js';
import { extInput } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-03-scoping-07';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- the code of the model ------------------------------------------------------------------------

/** @returns {never} */
function outside(/** @type {any} */ n) {
	throw new Error(`outside the model: ${n.type} ${n.operator ?? n.name ?? ''}`);
}

/** The primitive value of a literal, or undefined. */
function literal(/** @type {any} */ n) {
	if (n.type === 'Identifier' && n.name === 'undefined') return 'undef';
	if (n.type === 'UnaryExpression' && n.operator === '-' && Number.isInteger(n.argument.value)) return { num: { n: -n.argument.value } };
	if (n.type !== 'Literal' || n.regex || n.bigint) return undefined;
	if (n.value === null) return 'null';
	if (typeof n.value === 'string') return { str: { s: n.value } };
	if (typeof n.value === 'boolean') return { bool: { b: n.value } };
	return Number.isInteger(n.value) ? { num: { n: n.value } } : undefined;
}

const identifier = (/** @type {any} */ n) => (n.type === 'Identifier' ? n.name : outside(n));
const isConsoleLog = (/** @type {any} */ c) =>
	c.type === 'MemberExpression' && !c.computed && c.object.name === 'console' && c.property.name === 'log';

/** @returns {any} */
function expr(/** @type {any} */ n) {
	const l = literal(n);
	if (l !== undefined) return ['lit', l];
	switch (n.type) {
		case 'Identifier':
			return ['ref', n.name];
		case 'ArrayExpression':
			return ['list', n.elements.map((/** @type {any} */ e) => literal(e) ?? outside(e))];
		case 'UnaryExpression':
			return n.operator === 'typeof' ? ['typeof', identifier(n.argument)] : outside(n);
		case 'AssignmentExpression':
			if (n.operator === '=') return ['assign', identifier(n.left), expr(n.right)];
			return n.operator === '+=' ? ['compound', identifier(n.left), expr(n.right)] : logicalAssignment(n);
		case 'UpdateExpression':
			return ['update', identifier(n.argument), n.operator === '++' ? 1 : -1, n.prefix];
		case 'BinaryExpression':
			if (n.operator === '+') return ['add', expr(n.left), expr(n.right)];
			return n.operator === '===' ? ['eq', expr(n.left), expr(n.right)] : outside(n);
		case 'ConditionalExpression':
			return ['cond', expr(n.test), expr(n.consequent), expr(n.alternate)];
		case 'SequenceExpression':
			return n.expressions.map(expr).reduce((/** @type {any} */ a, /** @type {any} */ b) => ['seq', a, b]);
		case 'ArrowFunctionExpression':
			return ['arrow', n.params.map(identifier), n.body.type === 'BlockStatement' ? body(n.body.body) : ['return', expr(n.body)]];
		case 'CallExpression': {
			if (n.arguments.length > 1) return outside(n);
			const args = n.arguments.map(expr);
			if (isConsoleLog(n.callee)) return ['log', ...args];
			if (n.callee.name === '$state') return args[0] ?? ['lit', 'undef'];
			return ['call', expr(n.callee), ...args];
		}
		default:
			return outside(n);
	}
}

/**
 * `a ||= e`, `a &&= e`, `a ??= e` and `a -= 1` in the operators of the model, as ECMA-262 defines them for an identifier.
 * @returns {any}
 */
function logicalAssignment(/** @type {any} */ n) {
	const name = identifier(n.left);
	const old = ['ref', name];
	const assign = ['assign', name, expr(n.right)];
	switch (n.operator) {
		case '||=':
			return ['cond', old, old, assign];
		case '&&=':
			return ['cond', old, assign, old];
		case '??=':
			return ['cond', ['eq', old, ['lit', 'null']], assign, ['cond', ['eq', old, ['lit', 'undef']], assign, old]];
		case '-=':
			return Number.isInteger(n.right.value) ? ['compound', name, ['lit', { num: { n: -n.right.value } }]] : outside(n);
		default:
			return outside(n);
	}
}

/**
 * The statement `[a, b] = [x, y];` or `({ k: a, l: b } = { k: x, l: y });`: the values are evaluated in order and kept
 * in parameters of functions, and then the targets are assigned in order. No other destructuring is translated.
 * @returns {any}
 */
function destructuring(/** @type {any} */ n) {
	/** @type {any[]} */
	const targets = [];
	/** @type {any[]} */
	const values = [];
	if (n.left.type === 'ArrayPattern' && n.right.type === 'ArrayExpression' && n.left.elements.length === n.right.elements.length) {
		targets.push(...n.left.elements);
		values.push(...n.right.elements);
	} else if (n.left.type === 'ObjectPattern' && n.right.type === 'ObjectExpression' && n.left.properties.length === n.right.properties.length) {
		n.left.properties.forEach((/** @type {any} */ p, /** @type {number} */ i) => {
			const q = n.right.properties[i];
			if (p.computed || q.computed || p.type !== 'Property' || q.kind !== 'init' || p.key.name !== q.key.name) outside(p);
			targets.push(p.value);
			values.push(q.value);
		});
	} else return outside(n);
	const kept = (/** @type {number} */ i) => `value_${i}_of_the_pattern`;
	/** @type {any} */
	let code = ['block', ...targets.map((t, i) => ['expr', ['assign', identifier(t), ['ref', kept(i)]]])];
	for (let i = values.length - 1; i >= 0; i--) code = ['expr', ['call', ['arrow', [kept(i)], code], expr(values[i])]];
	return code;
}

const body = (/** @type {any[]} */ ss) => ['block', ...ss.map((s) => stmt(s))];

/** A statement; `nested` in a block, which has no scope of its own in the model. @returns {any} */
function stmt(/** @type {any} */ n, nested = false) {
	switch (n.type) {
		case 'EmptyStatement':
			return ['block'];
		case 'ExpressionStatement':
			if (n.expression.type === 'AssignmentExpression' && n.expression.left.type.endsWith('Pattern')) return destructuring(n.expression);
			return ['expr', expr(n.expression)];
		case 'ReturnStatement':
			return ['return', n.argument ? expr(n.argument) : ['lit', 'undef']];
		case 'VariableDeclaration':
			if (nested) return outside(n);
			return [
				'block',
				...n.declarations
					.filter((/** @type {any} */ d) => d.init || n.kind !== 'var')
					.map((/** @type {any} */ d) => ['decl', n.kind === 'var', identifier(d.id), d.init ? expr(d.init) : ['lit', 'undef']])
			];
		case 'FunctionDeclaration':
			return nested ? outside(n) : ['func', n.id.name, n.params.map(identifier), body(n.body.body)];
		case 'TryStatement': {
			// try { ... } catch (e) { console.log(e.name) }
			const [h] = n.handler.body.body;
			const c = h?.expression;
			if (n.finalizer || n.handler.body.body.length !== 1 || !isConsoleLog(c?.callee)) return outside(n);
			const a = c.arguments[0];
			if (a?.type !== 'MemberExpression' || a.object.name !== n.handler.param.name || a.property.name !== 'name') return outside(a ?? n);
			return ['try', ['block', ...n.block.body.map((/** @type {any} */ s) => stmt(s, true))]];
		}
		default:
			return outside(n);
	}
}

/** The code of every JavaScript fragment of a component. */
function code(/** @type {any} */ component) {
	/** @type {any[]} */
	const exprs = [];
	/** @type {any[]} */
	const stmts = [];
	(function walk(/** @type {any} */ v) {
		if (Array.isArray(v)) return v.forEach(walk);
		if (!v || typeof v !== 'object') return;
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') {
			const options = /** @type {const} */ ({ ecmaVersion: 'latest', sourceType: 'module' });
			if (v.kind === 'expression') exprs.push({ span: v.span, code: expr(parseExpressionAt(v.text, 0, options)) });
			if (v.kind === 'statement' || v.kind === 'declaration') {
				const [s] = parse(v.text, options).body;
				if (s.type !== 'ImportDeclaration') stmts.push({ span: v.span, code: stmt(s) });
			}
			return;
		}
		Object.values(v).forEach(walk);
	})({ fragment: component.fragment, scripts: component.scripts.map((/** @type {any} */ s) => s.body) });
	return { exprs, stmts };
}

// ---- cases ----------------------------------------------------------------------------------------

/**
 * `files`: the components, each after those that it imports; the last one is `main.svelte`. `globals`: properties of
 * the global object, which the module `setup.js` defines. `clicks`: the numbers of the clicked event handlers.
 * @typedef {{
 *   name: string, spec: string[], description: string, files: Record<string, string>, clicks?: number[],
 *   globals?: Record<string, string | number>, modes?: string[], options?: Record<string, any>
 * }} Case
 */

/** @type {Case[]} */
const cases = [];

cases.push({
	name: 'reference-before-declaration',
	spec: ['scope.resolution', 'scope.expr.evaluation'],
	description: 'References that precede the declaration in source order, in functions of both scripts and in the template, denote the variable and give its value at the time of evaluation; a function is available before its declaration, a var variable is undefined, and a let variable throws a ReferenceError',
	files: {
		'main.svelte': `<script module>
	const early = () => shared;
	try { console.log(shared); } catch (e) { console.log(e.name); }
	let shared = 'module';
	console.log(early());
</script>

<script>
	const read = () => typeof missing + ' ' + count + ' ' + late;
	console.log(double('a'));
	console.log(late);
	try { console.log(read()); } catch (e) { console.log(e.name); }
	try { count = 5; } catch (e) { console.log(e.name); }
	let count = $state(1);
	var late = 'late';
	console.log(read());
	count = 2;
	console.log(read());
	function double(x) { return x + x; }
</script>

<p>{after}</p>
{@render row('x')}
{#snippet row(v)}<i>{v}{count}{inner}</i>{@const inner = v + after}{/snippet}
{const after = 'after'}
<button onclick={() => { count++; console.log(read()); }}>{count}</button>
`
	},
	modes: ['client', 'server'],
	clicks: [0, 0]
});

cases.push({
	name: 'innermost-variable',
	spec: ['scope.resolution', 'scope.expr.evaluation'],
	description: 'One name, declared in the module, the instance, an each block, a snippet, a const tag, a declaration tag, a parameter and a function: each reference reads the variable of its own binding, also in handlers that run later',
	files: {
		'main.svelte': `<script module>
	let x = 'module';
	const module = () => x;
</script>

<script>
	let x = $state('instance');
	const instance = () => x;
	const nested = (x) => { const y = () => x; x = x + '?'; return y(); };
</script>

<p>{x} {module()} {instance()} {nested('argument')}</p>
{#each ['item 0', 'item 1'] as x, i}
	<button onclick={() => console.log(i + ' ' + x + ' ' + instance())}>{x}</button>
	{#if i === 1}
		{@const x = 'const ' + i}
		<button onclick={() => console.log(x)}>{x}</button>
	{/if}
{:else}
	{x}
{/each}
{#snippet s(x)}
	<button onclick={() => console.log(x)}>{x}</button>
	<div>{let x = $state('declaration')}<button onclick={() => (x += '!')}>{x}</button></div>
{/snippet}
{@render s('argument of ' + x)}
<button onclick={() => (x += '!')}>{x}</button>
`
	},
	clicks: [0, 1, 2, 3, 4, 5, 0, 3]
});

cases.push({
	name: 'template-places',
	spec: ['scope.expr.evaluation', 'scope.resolution'],
	description: 'The expressions of each kind of tag and attribute, and the names of shorthand directives, attributes and component tags, evaluate to the current values of the variables, after each change',
	files: {
		'Child.svelte': `<b>child</b>\n`,
		'Other.svelte': `<b>other</b>\n`,
		'main.svelte': `<script>
	import Child from './Child.svelte';
	import Other from './Other.svelte';
	let n = $state(0);
	let title = $state('t0');
	let color = $state('red');
	let active = $state(false);
	let Dynamic = $state(Child);
	let list = $state(['a']);
	const next = () => {
		n += 1;
		title = 't' + n;
		color = color === 'red' ? 'blue' : 'red';
		active = active === false;
		Dynamic = active ? Other : Child;
		list = n === 1 ? ['b', 'c'] : [];
	};
</script>

<button onclick={next}>{n}</button>
<p {title} class="base" class:active style:color lang="{title}-{n}">{n === 1 ? title : n}</p>
{#if n === 0}<i>zero</i>{:else if n === 1}<i>one</i>{:else}<i>more</i>{/if}
{#each list as item, i}<u>{item}{i}{n}</u>{:else}<u>none {n}</u>{/each}
{#key n}<s>{title}</s>{/key}
{#await n then value}<em>{value}{title}</em>{/await}
{#snippet show(v)}<q>{v}{n}</q>{/snippet}
{@render show(title)}
<Dynamic />
`
	},
	clicks: [0, 0, 0]
});

cases.push({
	name: 'global-reference',
	spec: ['scope.global', 'scope.expr.evaluation'],
	description: 'A name without a binding reads the property of the global object at the time of evaluation, in both scripts, the template and a handler; an assignment changes the property',
	files: {
		'main.svelte': `<script module>
	import './setup.js';
	console.log(specGlobal);
	const inModule = () => specGlobal;
</script>

<script>
	let n = $state(0);
	const seen = specGlobal + ' in the script';
	const read = (own) => own + specGlobal;
</script>

{#key n}
	<p title={specGlobal}>{specGlobal} {seen} {read('own ')} {typeof specGlobal}</p>
	{#each ['item'] as specGlobal}<p>{specGlobal} {inModule()}</p>{/each}
{/key}
<button onclick={() => { specGlobal = specGlobal + '!'; n++; console.log(specGlobal); console.log(inModule()); }}>{n}</button>
<button onclick={() => { specCount += 2; specCount++; console.log(specCount--); console.log(specCount); }}>count</button>
`
	},
	globals: { specGlobal: 'global', specCount: 1 },
	modes: ['client'],
	clicks: [0, 1, 0]
});

const missing = `	try { console.log(specMissing); } catch (e) { console.log(e.name); }
	try { specMissing = 1; } catch (e) { console.log(e.name); }
	try { specMissing += 1; } catch (e) { console.log(e.name); }
	try { specMissing++; } catch (e) { console.log(e.name); }
	try { specMissing(); } catch (e) { console.log(e.name); }
	console.log(typeof specMissing);`;
cases.push({
	name: 'global-missing',
	spec: ['scope.global'],
	description: 'A name without a binding for which the global object has no property throws a ReferenceError when it is read, called, assigned or updated, in both scripts and a template expression, and creates no property; typeof gives undefined',
	files: {
		'main.svelte': `<script module>
${missing}
</script>

<script>
${missing}
</script>

<p>{(() => {
${missing}
	return 'done';
})()} {typeof specMissing}</p>
`
	},
	modes: ['client', 'server']
});

cases.push({
	name: 'global-missing-handler',
	spec: ['scope.global'],
	description: 'In an event handler of the template, a name without a binding and without a property of the global object throws a ReferenceError in the same way',
	files: {
		'main.svelte': `<button onclick={() => {
${missing}
}}>log</button>
`
	},
	clicks: [0, 0]
});

// ---- hygiene ----

/** Names that the emitted code of the reference implementation and of the model use. */
const NAMES = ['root', 'root_1', 'fragment', 'fragment_1', 'text', 'text_1', 'button', 'p', 'node', 'node_1', 'consequent', 'alternate', 'Main', 'anchor', 'props', 'get', 'set', 'state', 'effect', 'push', 'renderer', 'item', 'index', 'collection', 'key', 'each', 'component', 'event'];

const shown = (/** @type {string[]} */ ns) => ns.map((n) => `{${n}}`).join(' ');
cases.push({
	name: 'hygiene-scripts',
	spec: ['scope.hygiene'],
	description: 'Variables of the instance script and of the module script with names that an implementation uses in the code for the template denote the variables of the component',
	files: {
		'main.svelte': `<script module>
${['template', 'first_child', 'sibling', 'append', 'fragment_2', 'span'].map((n) => `	let ${n} = 'm-${n}';`).join('\n')}
	const all = () => template + first_child + sibling + append + fragment_2 + span;
</script>

<script>
${NAMES.map((n, i) => `	let ${n} = ${i % 2 ? `$state('i-${n}')` : `'i-${n}'`};`).join('\n')}
</script>

<p>${shown(NAMES)}</p>
<p>{all()} ${shown(['template', 'first_child', 'sibling', 'append', 'fragment_2', 'span'])}</p>
{#if root}<span>{consequent}{root_1}</span>{:else}{alternate}{/if}
{#each ['1'] as x}<button onclick={() => (root_1 += x)}>{root_1}{text}{node}</button>{/each}
<button onclick={() => { const text_1 = 'local'; const button = (p) => p + text_1 + root; console.log(button('argument ') + get); }}>{button}</button>
`
	},
	clicks: [0, 1, 0]
});

cases.push({
	name: 'hygiene-template',
	spec: ['scope.hygiene'],
	description: 'Bindings of the template with names that an implementation uses there: each items and indexes, snippets and their parameters, const and declaration tags, and awaited values',
	files: {
		'main.svelte': `<script>
	let n = $state(0);
</script>

{#each ['x', 'y'] as each_item, index}
	{@const text = each_item + index}
	{@const button = text + n}
	{@const node = button + '/' + text}
	<button onclick={() => { console.log(node + text); n++; }}>{button}</button>
	<p>{text}{#if n}{@const consequent = 'c' + n}{@const p = 'p' + consequent}<i>{consequent}{p}{node}</i>{/if}</p>
{/each}
{#snippet fragment(root)}
	{let anchor = $state('anchor')}
	{const i = root + anchor}
	<i>{root}{anchor}{i}</i>
	<button onclick={() => (anchor += '!')}>{anchor}</button>
	{#if n === 0}{@render root_1('nested')}{/if}
{/snippet}
{#snippet root_1(node)}<u>{node}{n}</u>{/snippet}
{@render fragment('argument')}
{#await 'value' then event}<em>{event}{n}</em>{/await}
{#key n}{@const alternate = n + 'k'}<b>{alternate}</b>{/key}
`
	},
	clicks: [0, 2, 1]
});

cases.push({
	name: 'hygiene-globals',
	spec: ['scope.hygiene-globals', 'scope.global'],
	description: 'Global references with names that an implementation uses in generated code read the properties of the global object, in the scripts, the template and a handler, also when a nested scope declares the same name',
	files: {
		'main.svelte': `<script module>
	import './setup.js';
	console.log(root + ' ' + fragment + ' ' + Main);
</script>

<script>
	let n = $state(0);
	const all = () => ${['text', 'node', 'button', 'root_1', 'anchor', 'props', 'push', 'Main'].join(' + ')};
	console.log(all());
</script>

<p>${shown(NAMES)}</p>
{#if n === 0}<p>{consequent}{p}{text}{fragment}</p>{:else}<p>{alternate}{p}{text_1}{fragment_1}</p>{/if}
{#each ['1'] as text}<button onclick={() => { n++; console.log(text + node + button + item + all()); }}>{text}{node}</button>{/each}
{text}
`
	},
	globals: Object.fromEntries(NAMES.map((n) => [n, `g-${n}`])),
	modes: ['client', 'server'],
	clicks: [0]
});

cases.push({
	name: 'hygiene-component-name',
	spec: ['scope.hygiene', 'scope.hygiene-globals'],
	description: 'The name of the component is the name of a variable in one component and of a global reference in another',
	files: {
		'Child.svelte': `<script>
	const Panel = 'variable';
</script>

<p>{Panel} {typeof Panel}</p>
`,
		'main.svelte': `<script>
	import './setup.js';
	import Child from './Child.svelte';
	console.log(Panel);
</script>

<p>{Panel}</p>
<Child />
`
	},
	globals: { Panel: 'global' },
	options: { name: 'Panel' }
});

// ---- instances ----

cases.push({
	name: 'instances',
	spec: ['scope.per-instance'],
	description: 'Each instance has its own variables of the instance script and of the template, also after changes in the others, and all share the variables of the module script, which is evaluated once',
	files: {
		'Child.svelte': `<script module>
	console.log('module');
	let created = 0;
	let total = $state(0);
</script>

<script>
	created++;
	const id = 'child ' + created;
	let own = $state(0);
	const report = () => id + ' own ' + own + ' total ' + total + ' created ' + created;
	console.log(report());
</script>

<div>
	{let inner = $state(0)}
	<button onclick={() => { own++; total++; console.log(report()); }}>{id} {own} {total}</button>
	<button onclick={() => inner++}>{inner}</button>
	{#each ['a', 'b'] as x}
		{let item = $state(0)}
		<button onclick={() => item++}>{x} {item}</button>
	{/each}
</div>
`,
		'main.svelte': `<script>
	import Child from './Child.svelte';
	let more = $state(false);
</script>

<Child />
{#each ['1', '2'] as x}<i>{x}</i><Child />{/each}
<button onclick={() => (more = more === false)}>more</button>
{#if more}<Child />{/if}
`
	},
	modes: ['client', 'server'],
	clicks: [0, 4, 1, 6, 7, 12, 13, 12, 12]
});

cases.push({
	name: 'fragment-instances',
	spec: ['scope.per-instance', 'scope.expr.evaluation'],
	description: 'Each rendering of a snippet and each iteration of an each block has its own variables; a branch that is created again gets new ones',
	files: {
		'main.svelte': `<script>
	let shown = $state(true);
</script>

{#snippet counter(label)}
	{let n = $state(0)}
	<button onclick={() => { n++; console.log(label + n); }}>{label} {n}</button>
{/snippet}
{@render counter('first')}
{@render counter('second')}
{#if shown}{let kept = $state(0)}<button onclick={() => kept++}>{kept}</button>{@render counter('third')}{/if}
<button onclick={() => (shown = shown === false)}>toggle</button>
`
	},
	clicks: [0, 1, 1, 2, 3, 4, 2, 2]
});

// ---- assignments ----

cases.push({
	name: 'assignment',
	spec: ['scope.assign.template-runtime'],
	description: 'Assignments of a handler in the template and the same assignments in functions of the instance script have the same values and change the same variables: state, plain and module variables, a function name; in the template also the variables of the template',
	files: {
		'main.svelte': `<script module>
	let shared = 0;
</script>

<script>
	let state = $state(0);
	let plain = 0;
	function fn() { return 'fn'; }
	const show = () => console.log(state + ' ' + plain + ' ' + shared + ' ' + typeof fn);
	const inScript = () => {
		console.log((state = 5));
		console.log((state += 2));
		console.log(state++);
		console.log(++state);
		console.log((plain = shared = 7));
		console.log(plain--);
		console.log((fn = 'assigned'));
		show();
	};
	const reset = () => { state = plain = shared = 0; };
</script>

<p>{state}</p>
<button onclick={inScript}>script</button>
<button onclick={reset}>reset</button>
<button onclick={() => {
	console.log((state = 5));
	console.log((state += 2));
	console.log(state++);
	console.log(++state);
	console.log((plain = shared = 7));
	console.log(plain--);
	console.log((fn = 'assigned'));
	show();
}}>template</button>
{let declared = $state('d')}
{#each ['x'] as item}
	{let nested = $state('n')}
	<button onclick={() => { state++; nested += item; declared = nested + state; console.log(declared); show(); }}>{nested}{declared}{state}</button>
	<button onclick={() => { const state = 'local'; const assign = (plain) => (plain = plain + state); console.log(assign('p')); show(); }}>shadowed</button>
{/each}
`
	},
	modes: ['client'],
	clicks: [0, 1, 2, 3, 3, 4]
});

const operators = `	console.log((state ||= 3));
	console.log((state ||= 4));
	console.log((state &&= 5));
	console.log((state -= 1));
	console.log((empty ??= 'filled'));
	console.log((empty ??= 'again'));
	console.log((plain &&= 'never'));
	console.log((shared ||= 'shared'));
	[state, plain] = [plain, state];
	console.log(state + ' ' + plain);
	({ state, other: plain } = { state: plain, other: shared });
	show();`;
cases.push({
	name: 'assignment-operators',
	spec: ['scope.assign.template-runtime'],
	description: 'Logical assignments, -= and destructuring assignments of a handler in the template and of a function of the instance script have the same values and change the same variables; in an each block they assign the variables of the template that shadow those of the script',
	files: {
		'main.svelte': `<script module>
	let shared = null;
</script>

<script>
	let state = $state(0);
	let empty = $state();
	let plain = 0;
	const show = () => console.log(state + ' ' + empty + ' ' + plain + ' ' + shared);
	const inScript = () => {
	${operators.replaceAll('\n', '\n\t')}
	};
	const reset = () => { state = plain = 0; empty = undefined; shared = null; };
</script>

<p>{state} {empty}</p>
<button onclick={inScript}>script</button>
<button onclick={reset}>reset</button>
<button onclick={() => {
${operators}
}}>template</button>
{#each ['x'] as item}
	{let state = $state('own')}
	{let empty = $state(null)}
	<button onclick={() => {
		empty ??= item;
		[state, empty] = [empty, state];
		plain ||= state;
		show();
	}}>{state} {empty}</button>
{/each}
`
	},
	modes: ['client'],
	clicks: [0, 1, 2, 1, 3, 3]
});

cases.push({
	name: 'assignment-in-tag',
	spec: ['scope.assign.template-runtime', 'scope.expr.evaluation'],
	description: 'Assignments that an expression tag and an attribute evaluate change the variables of the instance script and of the module script, which functions of the scripts then read',
	files: {
		'main.svelte': `<script module>
	let shared = 0;
	const inModule = () => shared;
</script>

<script>
	let plain = 0;
	const inScript = () => plain;
</script>

<p>{(plain = 5, plain += 2, console.log(plain++), console.log(++plain), shared = plain + 'm', inScript() + '/' + inModule())}</p>
{#if true}<p title={(plain = 'title', inScript())}></p>{/if}
`
	}
});

// ---- snippets ----

cases.push({
	name: 'top-level-snippet',
	spec: ['scope.top-level-snippet', 'scope.resolution'],
	description: 'The snippets of the root fragment have their values before the first statement of the instance script, whatever the order, and the script can store, compare and pass them; one shadows a variable of the module script',
	files: {
		'main.svelte': `{@render chosen('before')}

<script module>
	let shadowed = 'module';
	const inModule = () => typeof shadowed;
</script>

<script>
	console.log(typeof first + ' ' + typeof second + ' ' + typeof shadowed + ' ' + inModule());
	let word = $state('word');
	let chosen = $state(first);
	const same = () => typeof chosen + typeof second;
	function pick(x) { chosen = x; }
	console.log(same());
</script>

{#snippet first(x)}<p>first {x} {word}</p>{/snippet}
{#snippet second(x)}<div>second {x} {word}{@render first('nested')}</div>{/snippet}
{#snippet shadowed(x)}<p>{x} {word} {typeof shadowed}</p>{/snippet}
<button onclick={() => pick(second)}>second</button>
<button onclick={() => pick(shadowed)}>shadowed</button>
<button onclick={() => (word += '!')}>word</button>
`
	},
	clicks: [0, 1, 2]
});

/**
 * Store subscriptions with the name of a snippet: the model (`check-stores`) gives the error, or none.
 * @type {{ name: string, description: string, source: string }[]}
 */
const stores = [
	{
		name: 'store-in-template',
		description: '$row in the template, for a snippet row of the root fragment',
		source: `{#snippet row()}<p>row</p>{/snippet}\n{$row}\n`
	},
	{
		name: 'store-in-nested-fragment',
		description: '$row in an event handler of a nested fragment, for a snippet row of the root fragment',
		source: `{#snippet row()}<p>row</p>{/snippet}\n{#if true}<button onclick={() => console.log($row)}>log</button>{/if}\n`
	},
	{
		name: 'store-in-script',
		description: '$row in the instance script, for a snippet row of the root fragment',
		source: `<script>\n\tconsole.log(typeof row, $row);\n</script>\n\n{#snippet row()}<p>row</p>{/snippet}\n`
	},
	{
		name: 'store-of-module',
		description: '$row in the instance script, for a store row of the module script that a snippet row shadows',
		source: `<script module>\n\timport { row } from './stores.js';\n</script>\n\n<script>\n\tconsole.log($row);\n</script>\n\n{#snippet row()}<p>row</p>{/snippet}\n`
	}
];

// ---- the model ------------------------------------------------------------------------------------

/** The name of the component function of the reference implementation. */
const functionName = (/** @type {string} */ file, /** @type {Case} */ c) => c.options?.name ?? file[0].toUpperCase() + file.slice(1, -7);

function input(/** @type {Case} */ c) {
	const names = Object.keys(c.files);
	const units = names.map((file) => {
		const { component, static: facts } = convert(c.files[file], { runes: true });
		return {
			component,
			static: facts,
			...code(component),
			imports: names.map((n, i) => [`./${n}`, i]),
			name: functionName(file, c)
		};
	});
	return {
		units,
		globals: Object.entries(c.globals ?? {}).map(([n, v]) => [n, typeof v === 'number' ? { num: { n: v } } : { str: { s: v } }]),
		ops: (c.clicks ?? []).map((i) => ({ click: { i } }))
	};
}

const escape = (/** @type {string} */ s) => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;');

/** @returns {string} */
function html(/** @type {any} */ t) {
	if (Array.isArray(t)) return t.map(html).join('');
	if ('text' in t) return escape(t.text);
	const active = t.attributes.filter(([n]) => n.startsWith('class:')).map(([n]) => ` ${n.slice(6)}`);
	const attributes = t.attributes.map(([/** @type {string} */ n, /** @type {string} */ v]) => {
		if (n.startsWith('class:')) return '';
		if (n === 'class') return ` class="${v}${active.join('')}"`;
		if (n.startsWith('style:')) return ` style="${n.slice(6)}: ${v};"`;
		return ` ${n}="${escape(v).replaceAll('"', '&quot;')}"`;
	});
	return `<${t.tag}${attributes.join('')}>${html(t.children)}</${t.tag}>`;
}

const logged = (/** @type {any} */ v) => (v && typeof v === 'object' && v.undef ? 'undefined' : JSON.stringify(v));

/** The expected DOM and logged values after the creation and after each click. */
function expected(/** @type {Case} */ c) {
	const out = JSON.parse(execFileSync(BIN, ['scopes-run'], { input: JSON.stringify(input(c)), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${c.name}: ${out.error}`);
	if (out.reserved) throw new Error(`${c.name}: a name of the component is reserved`);
	const { steps, logs } = out.run;
	if (steps.length !== (c.clicks?.length ?? 0) + 1 || steps.some((/** @type {any} */ s) => s.error)) {
		throw new Error(`${c.name}: ${JSON.stringify(steps.at(-1).error ?? steps)}`);
	}
	// a case about generated names has to need the distinct ones
	if (c.spec.some((r) => r.startsWith('scope.hygiene')) && !out.naive.steps.some((/** @type {any} */ s) => s.error === 'crash')) {
		throw new Error(`${c.name}: no generated name collides`);
	}
	return steps.map((/** @type {any} */ s, /** @type {number} */ i) => ({
		html: html(s.tree).replace(/\s+/g, ' ').trim(),
		logs: logs.slice(i ? steps[i - 1].logged : 0, s.logged).map(logged)
	}));
}

function testFile(/** @type {Case} */ c) {
	const [first, ...rest] = expected(c);
	const modes = c.modes ?? ['client', 'server', 'hydrate'];
	const options = { runes: true, ...c.options };
	return `// Generated by tools/lean-packages/03-scoping-07.js. Do not edit.
import { defineTest } from '#harness';

/** The clicked event handler, the DOM after the click and the values that it logs. */
const clicks = [
${rest.map((/** @type {any} */ s, /** @type {number} */ i) => `	{ button: ${c.clicks?.[i]}, html: ${JSON.stringify(s.html)}, logs: [${s.logs.join(', ')}] }`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(c.description)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},
	compileOptions: ${JSON.stringify(options)},${c.globals ? '\n	isolate: true,' : ''}
	html: ${JSON.stringify(first.html)},
${
	modes.includes('server')
		? `
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [${first.logs.join(', ')}]);
	},
`
		: ''
}
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs.splice(0), [${first.logs.join(', ')}]);
		for (const { button, html, logs: values } of clicks) {
			target.querySelectorAll('button')[button].click();
			flushSync();
			assert.htmlEqual(target.innerHTML, html);
			assert.deepEqual(logs.splice(0), values);
		}
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c));
	for (const [f, text] of Object.entries(c.files)) files.set(`${c.name}/${f}`, text);
	if (c.globals) {
		const lines = Object.entries(c.globals).map(([n, v]) => `globalThis.${n} = ${typeof v === 'number' ? v : `'${v}'`};\n`);
		files.set(`${c.name}/setup.js`, `// The properties of the global object that the component reads.\n${lines.join('')}`);
	}
}

/** @type {any[]} */
const checked = JSON.parse(
	execFileSync(BIN, ['check-stores'], { input: JSON.stringify(stores.map((c) => extInput(convert(c.source, {}), c.source))), encoding: 'utf8' })
);
stores.forEach((c, i) => {
	const codes = checked[i].diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code);
	if (checked[i].error || codes.length > 1) throw new Error(`${c.name}: ${JSON.stringify(checked[i])}`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/03-scoping-07.js. Do not edit.
import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet"],
	description: ${JSON.stringify(`${c.description}: ${codes[0] ?? 'no error'}`)},
	kind: '${codes.length ? 'compile-error' : 'compile'}'${codes.length ? `,\n	error: { code: '${codes[0]}' }` : ''}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra file ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing file ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different file ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${NAME}: ${cases.length + stores.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${NAME}: wrote ${cases.length + stores.length} tests`);
}
