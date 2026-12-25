#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-04-state-03) for the compile-time warnings
 * about state (sec-state-warnings, sec-state-fields-warnings) and the assignments that never cause
 * `assignment_value_stale` (sec-state-dev-assignment-value-stale) from the Lean model:
 * `svelte-model pkg-04-state-03` (formal/lean/SvelteStatic/Pkg04State03*.lean), the definitions that
 * the theorems of the package are about:
 *
 * - local-*: `state_referenced_locally` for state variables (state.warn.referenced-locally and its
 *   exemptions);
 * - specifier-*: export specifiers as reassignments (state.variable.reassigned-export-specifier);
 * - update-*: `non_reactive_update` (state.warn.non-reactive-update and its exemptions);
 * - perf-*: `perf_avoid_inline_class` and `perf_avoid_nested_class`;
 * - stale-*: runs of components compiled in development mode
 *   (state.dev.assignment-value-stale-statement).
 *
 * A test holds several similar inputs that all cause the warning, or that all do not cause it, so
 * that a wrong number of warnings shows a fault. The syntax trees are those of `svelte/compiler`
 * `parse`: only the parser is taken from the reference, and the expected warnings are those of the
 * model.
 *
 * Not generated, because the reference has a defect:
 * - a variable declared and read in a function in a `bind:` directive
 *   (`bind:value={() => v, (x) => { const s = $state(1); v = x + s; }}`, no warning), or in the
 *   default value of a parameter (Annex F);
 * - functions in `bind:this` inside a block (`{#if f}<div bind:this={() => x, (v) => (x = v)} />{/if}`,
 *   `non_reactive_update` for a reference inside a function);
 * - a constant, a function or a class that is reassigned or named by an export specifier
 *   (`const v = {}; export { v };` and `{v}`, `non_reactive_update` although it is no plain
 *   variable);
 * - event attributes of `svelte:window`, `svelte:document` and `svelte:body` whose arrow function has
 *   an assignment as its body, and `bind:` directives of `svelte:self` (`assignment_value_stale` is
 *   emitted);
 * - a class in a legacy `$:` statement (each performance warning is emitted twice).
 * Not generated, because the specification does not define it or its text is unclear: a read before
 * the declaration, an export specifier after the reference, `bind:this` to a member expression with
 * a variable in it, and reassigned function and class declarations.
 *
 *   node tools/lean-packages/04-state-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { cpMap, esConverter } from '../lean-check/es.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-04-state-03');
const check = process.argv.includes('--check');

/** Runs a command of the model on one input or an array of inputs. @param {string} cmd @param {any} input */
const model = (cmd, input) => JSON.parse(execFileSync(MODEL, [cmd], { input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString());

// ---- the syntax trees --------------------------------------------------------------------------

/** The nodes that the model keeps as `node`s and `esConverter` removes. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) {
		const inner = o.expression ?? o.declaration;
		return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner };
	}
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The value of a `let:` directive as a binding pattern (Annex B): `parse` gives an object or array
 *  literal. @param {any} n @returns {any} */
function patternOf(n) {
	if (n?.type === 'ObjectExpression') return { ...n, type: 'ObjectPattern', properties: n.properties.map(patternOf) };
	if (n?.type === 'ArrayExpression') return { ...n, type: 'ArrayPattern', elements: n.elements.map(patternOf) };
	if (n?.type === 'Property') return { ...n, value: patternOf(n.value) };
	if (n?.type === 'SpreadElement') return { ...n, type: 'RestElement', argument: patternOf(n.argument) };
	return n;
}

/** The syntax trees of the statements of the scripts and of every JavaScript fragment of the
 *  template of a component. @param {string} source */
function treesOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const { conv } = esConverter(cpMap(source));
	/** @type {any[]} */
	const trees = [];
	const js = (/** @type {any} */ n) => trees.push(unmark(conv(mark(n))));
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		if (n.type === 'LetDirective') return void (n.expression && js(patternOf(n.expression)));
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return { ast, trees };
}

/** The input of the model for a file. @param {string} file @param {string} source */
function inputOf(file, source) {
	if (file.endsWith('.svelte')) return { component: convert(source).component, trees: treesOf(source).trees };
	const ts = file.endsWith('.ts') ? ' lang="ts"' : '';
	return { roots: treesOf(`<script module${ts}>${source}</script>`).trees };
}

// ---- the static cases --------------------------------------------------------------------------

const LOCAL = 'state.warn.referenced-locally';
const CLOSURE = 'state.warn.referenced-locally-closure';
const OBJECT = 'state.warn.referenced-locally-object';
const FALLBACK = 'state.warn.referenced-locally-props-fallback';
const INSPECT = 'state.warn.referenced-locally-inspect';
const SPECIFIER = 'state.variable.reassigned-export-specifier';
const UPDATE = 'state.warn.non-reactive-update';
const THIS = 'state.warn.non-reactive-update-bind-this';
const HANDLER = 'state.warn.non-reactive-update-handler';
const INLINE = 'state.perf.inline-class';
const NESTED = 'state.perf.nested-class';
const STALE = 'state.dev.assignment-value-stale-statement';

/** @type {Array<{ name: string, spec: string[], description: string, file: string, source: string }>} */
const cases = [];
const add = (/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {string} */ source, file = 'main.svelte') =>
	cases.push({ name, spec, description, file, source: source.endsWith('\n') ? source : source + '\n' });

const indent = (/** @type {string} */ s) => s.replace(/^(?=.)/gm, '\t');
const script = (/** @type {string | string[]} */ s) => `<script>\n${indent([s].flat().join('\n'))}\n</script>\n`;
const moduleScript = (/** @type {string | string[]} */ s) => `<script module>\n${indent([s].flat().join('\n'))}\n</script>\n`;
const component = (/** @type {string | string[]} */ s, /** @type {string | string[]} */ t = []) => [script(s), ...[t].flat()].join('\n');
/** A component whose runes mode does not depend on a rune. */
const runes = (/** @type {string | string[]} */ s, /** @type {string | string[]} */ t = []) => '<svelte:options runes={true} />\n\n' + component(s, t);
/** One line per input, with X for a name of its own. @param {string[]} lines */
const each = (lines) => lines.map((l, i) => l.replace(/\bX\b/g, `v${i}`));

const MODULE = 'main.svelte.js';

// state_referenced_locally: which variables are locally referenceable
add('local-argument', [LOCAL], 'reads of state variables that are never reassigned, with a statically non-proxyable argument',
	component(each(['$state(0)', "$state('a')", '$state(null)', '$state(/a/)', '$state(`a`)', '$state(-1)', '$state(1 + 1)', '$state(() => 1)', '$state(function () {})', '$state(undefined)', '$state.raw({})', '$state.raw()'].map((r) => `let X = ${r};\nconsole.log(X);`))));
add('local-argument-name', [LOCAL], 'reads of state variables whose argument is the name of a variable that is never reassigned and is initialized with a primitive',
	component(['const c = 1;', 'var w = `a`;', "let { l } = 'abc';", ...each(['let X = $state(c);\nconsole.log(X);', 'let X = $state(w);\nconsole.log(X);', 'let X = $state(l);\nconsole.log(X);'])]));
add('local-object', [OBJECT], 'reads of state variables that are never reassigned, with an argument that is not statically non-proxyable, or without one',
	component(['const o = {};', 'let r = 1;', 'r = 2;', 'let n;', 'const f = () => 1;', 'function g() {}', ...each(['', '{}', '[]', 'f()', 'new Map()', 'o.x', 'o', 'r', 'n', 'g', '1 && 2', 'f ? 1 : 2', '(0, 1)', 'class {}'].map((a) => `let X = $state(${a});\nconsole.log(X);`)), 'let { p, q: [s] } = $state({ q: [1] });', 'console.log(p, s);']));
add('local-object-member', [OBJECT], 'writes to and reads of members of a state variable do not reassign it',
	component(['let v = $state({ a: 1 });', 'v.a = 2;', 'v.a++;', '[v.a] = [3];', 'v.b = v.a;']));
/** Ways to reassign: statement or markup. @type {Array<[string, string]>} */
const REASSIGN = [
	['X = {};', ''],
	['X ??= {};', ''],
	['X++;', ''],
	['[X] = [{}];', ''],
	['({ a: X } = { a: {} });', ''],
	['[...X] = [{}];', ''],
	['[X = {}] = [];', ''],
	['const fX = () => (X = {});', ''],
	['', '<input bind:value={X} />'],
	['', '<p bind:this={X}></p>'],
	['', '<button onclick={() => (X = {})}>x</button>']
];
const named = (/** @type {string} */ s, /** @type {number} */ i) => s.replace(/X\b/g, `v${i}`);
add('local-reassigned', [LOCAL], 'reads of state variables with an object that are reassigned: by an assignment, directly or in a pattern, an update or a binding, anywhere in the component',
	component([...REASSIGN.map((_, i) => `let v${i} = $state({});`), ...REASSIGN.map(([s], i) => named(s, i)).filter(Boolean).map((s) => `function set${s.match(/v\d+/)?.[0]}() {\n\t${s}\n}`), ...REASSIGN.map((_, i) => `console.log(v${i});`)], REASSIGN.map(([, t], i) => named(t, i)).filter(Boolean)));

/** Statements that read v. */
const READS = [
	'console.log(v);',
	'let s0 = $state([v]);',
	'let { d = v } = {};',
	'if (v) {\n\tconsole.log(`${v}`);\n}',
	'class A {\n\tx = v;\n\tstatic y = v;\n\t[v] = 1;\n\tstatic {\n\t\tconsole.log(v);\n\t}\n}',
	'console.log({ v }, v.x, typeof v);',
	'[v] = [1];',
	'for (v of [1]) console.log(1);',
	'v = v + 1;',
	'v.x = 1;',
	'function f(x = v) {\n\tconsole.log(x);\n}'
];
for (const [k, file, wrap, d] of /** @type {Array<[string, string, (s: string) => string, string]>} */ ([
	['module', MODULE, (s) => s, 'a Svelte module'],
	['instance', 'main.svelte', script, 'the instance script'],
	['module-script', 'main.svelte', moduleScript, 'the module script']
])) {
	const reads = k === 'instance' ? READS : [READS[0], READS[4]];
	add(`local-read-${k}`, [LOCAL], `reads of a state variable in the function of its declaration, at the top level of ${d}: arguments, initializers, class fields and static blocks, targets of a pattern and of for...of`, wrap(['let v = $state(0);', ...reads].join('\n')), file);
	add(`local-closure-${k}`, [CLOSURE], `reads of a state variable inside nested functions, in ${d}`, wrap(['let v = $state(0);', 'v = 1;', 'function f() {\n\treturn v;\n}', 'const g = (x) => x + v;', 'class A {\n\tx = () => v;\n\tm() {\n\t\treturn v;\n\t}\n\tget y() {\n\t\treturn v;\n\t}\n}', 'const d = $derived.by(() => v);', 'const e = $derived(v + 1);', '$effect.root(() => {\n\tconsole.log(v);\n});'].join('\n')), file);
}
add('local-write', [LOCAL], 'the declaration, an assignment, a compound assignment, an update and an export specifier do not read the variable', component(['let v = $state(0);', 'v = 1;', 'v += 1;', 'v ??= 1;', 'v++;', '--v;', 'export { v };']));
add('local-function', [LOCAL, CLOSURE], 'a state variable declared in a function: the read in the same function causes the warning, the read in a nested function does not, and neither does a parameter of the same name', component(['function f() {\n\tlet v = $state(0);\n\tconsole.log(v);\n\treturn () => v;\n}', 'function g() {\n\tlet w = $state(0);\n\treturn (x) => x + w;\n}', 'let u = $state(0);', 'function h(u) {\n\treturn u;\n}', 'console.log(f, g, h);']));
add('local-template', [CLOSURE], 'reads of a state variable in the template, outside and inside functions', component(['let v = $state(0);', 'v = 1;', 'const act = (node, x) => x;'], ['{v}{@html v}', '<p title={v} class="a {v}" style:color={v} class:a={v} use:act={v} {@attach () => v} {...{ v }}>x</p>', '{#if v}{@const c = v}{c}{/if}', '{#each [v] as x (x)}{x + v}{/each}', '{#key v}{v}{/key}', '{#await v then x}{x}{/await}', '{#snippet s(x = v)}{x}{/snippet}', '{@render s(v)}', '<button onclick={() => console.log(v)}>x</button>']));
add('local-handler', [LOCAL], 'a state variable that is declared and read in a function of the template', component('$effect(() => {});', "<button onclick={() => { let v = $state(0); console.log(v); }}>x</button>"));
add('local-tag', [LOCAL, CLOSURE, 'decl.warn.referenced-locally'], 'a state variable of a declaration tag: a read in a declaration tag of the same fragment causes the warning, a read in a function or in an expression tag does not', "{let v = $state(0)}\n{let e = [v]}\n{let g = () => v}\n{v}{e}{g()}");
add('local-props-fallback', [FALLBACK], 'reads of state variables in the fallbacks of $props()', component(['let v = $state(0);', 'let r = $state.raw({});', 'let { a = v, b = [r], c: d = `${v}`, e = $bindable(v) } = $props();'], '{a}{b}{d}{e}'));
add('local-other-fallback', [FALLBACK], 'reads of a state variable in the fallbacks of other destructuring patterns', component(['let v = $state(0);', 'const o = {};', 'let { a = v } = o;', 'let [b = v] = [];', 'let { c = v } = $state({});', 'let { d = v } = $derived(o);', 'console.log(() => [a, b, c, d]);']));
add('local-inspect', [INSPECT], 'reads of state variables in the arguments of $inspect, with and without a call of with', component(['let v = $state(0);', 'let r = $state.raw({});', '$inspect(v, r);', '$inspect([{ v }], v + 1);', '$inspect(v).with(console.log);', 'function f() {\n\tlet w = $state(0);\n\t$inspect(w);\n}']));
add('local-inspect-with', [INSPECT], 'a read in the argument of the call of with is not in the arguments of $inspect; neither is an argument of a parameter named $inspect', component(['let v = $state.raw(console.log);', '$inspect(1).with(v);', 'function f($inspect) {\n\tlet w = $state(0);\n\t$inspect(w);\n}']));

// export specifiers
add('specifier-local', [SPECIFIER], 'state variables with an object that nothing assigns but that an export specifier of the instance script names: the reads cause state_referenced_locally', component(['let v = $state({});', 'let w = $state([]);', 'let u = $state({});', 'export { v, w as x };', 'console.log(v, w, u);']));
add('specifier-update', [SPECIFIER, UPDATE], 'plain variables that nothing assigns but that an export specifier of the instance script names: non_reactive_update', runes(['let v = 0;', 'var w = 0;', 'let u = 0;', 'export { v, w as x };'], '{v}{w}{u}'));
add('specifier-module', [SPECIFIER], 'an export specifier of the module script does not reassign the variable', '<svelte:options runes={true} />\n\n' + moduleScript(['let v = 0;', 'let s = $state({});', 'export { v, s };', 'console.log(s);']) + '\n{v}');

// non_reactive_update
/** References in the template outside every function. */
const PLACES = ['{X}', '{@html X}', '<p title={X}>x</p>', '<p title="a{X}">x</p>', '<p {...X}>x</p>', '<p {@attach X}>x</p>', '<p use:X>x</p>', '<p transition:X>x</p>', '<p class:a={X}>x</p>', '<p class:X>x</p>', '<p style:color={X}>x</p>', '<p style:X>x</p>', '<button onclick={X}>x</button>', '{#if X}x{/if}', '{#each X as x}{x}{/each}', '{#each [1] as x (X)}{x}{/each}', '{#await X}x{/await}', '{#key X}x{/key}', '{#if true}{@const c = X}{c}{/if}', '{#snippet sX()}{X}{/snippet}', '<svelte:element this={X}>x</svelte:element>', '<X.B />', '{[X].map((x) => x)}'];
const place = (/** @type {string} */ s, /** @type {number} */ i) => s.replace(/X(?=\b)/g, `v${i}`);
const declare = (/** @type {any[]} */ l, init = '') => l.map((_, i) => `let v${i}${init};`);
const setAll = (/** @type {any[]} */ l) => `export function set(x) {\n${l.map((_, i) => `\tv${i} = x;`).join('\n')}\n}`;
add('update-places', [UPDATE], 'a reassigned plain variable for each place of a reference in the template outside every function', runes([...declare(PLACES), setAll(PLACES)], PLACES.map(place)));
add('update-not-reassigned', [UPDATE], 'plain variables that are referenced in the template and are not reassigned, or of which only a member is assigned', runes([...declare(PLACES.slice(0, 4)), 'let o = {};', 'o.x = 1;'], [...PLACES.slice(0, 4).map(place), '<p bind:this={o.p}>{o.x}</p>']));
add('update-kinds', [UPDATE], 'a let and a var of each script, a destructured variable, and a var in a block, each reassigned', '<svelte:options runes={true} />\n\n' + moduleScript(['let a = 0;', 'var b = 0;', 'export function setModule() {\n\ta = b = 1;\n}']) + '\n' + component(['let c, d = 1;', 'var e;', 'let { f, g: [h = 1, ...i] } = { g: [] };', '{\n\tvar j = 1;\n}', 'export function set() {\n\ta = c = d = e = f = h = i = j = 1;\n}'], '{a}{b}{c}{d}{e}{f}{h}{i}{j}'));
add('update-runes', [UPDATE], 'reassigned variables declared with a rune are not plain variables', component(['let a = $state(0);', 'let b = $state.raw(0);', 'let c = $derived(1);', 'let d = $derived.by(() => 1);', 'let { e, ...f } = $props();', 'let { g } = $state({ g: 1 });', 'export function set() {\n\ta = b = c = d = e = g = 1;\n}'], '{a}{b}{c}{d}{e}{f.x}{g}'));
add('update-writes', [UPDATE], 'each way to reassign a plain variable', runes([...REASSIGN.map((_, i) => `let v${i};`), ...REASSIGN.map(([s], i) => named(s, i)).filter(Boolean).map((s) => `export function set${s.match(/v\d+/)?.[0]}() {\n\t${s}\n}`)], [...REASSIGN.map(([, t], i) => named(t, i)).filter(Boolean), REASSIGN.map((_, i) => `{v${i}}`).join('')]));
add('update-once', [UPDATE], 'one warning for a variable that is referenced several times', runes(['let v = 0;', 'export function set() {\n\tv = 1;\n\tv = 2;\n}'], ['{v}{v}<p title={v}>{v}</p>', '{#if v}{v}{/if}']));
add('update-shadowed', [UPDATE], 'a reference to another variable of the same name, or to the store of the variable, is not a reference to it', runes(["import { writable } from 'svelte/store';", 'let v = 0;', 'let w = writable(0);', 'export function set() {\n\tv = 1;\n\tw = writable(1);\n}'], ['{#each [1] as v}{v}{/each}', '{#snippet s(v)}{v}{/snippet}', '{@render s(1)}', '{$w}']));
add('update-legacy', [UPDATE], 'in legacy mode there is no warning', component(['let v = 0;', 'export function set() {\n\tv = 1;\n}'], '{v}'));

add('update-this', [THIS], 'targets of bind:this of elements and components outside every if, each, await and key block', runes(["import B from './B.svelte';", ...declare([0, 1, 2, 3, 4]), 'export const get = () => [v0, v1, v2, v3, v4];'], ['<p bind:this={v0}></p>', '<div><section><p bind:this={v1}></p></section></div>', '<B bind:this={v2} />', '<B><p bind:this={v3}></p></B>', '{#snippet s()}<p bind:this={v4}></p>{/snippet}', '{@render s()}']));
/** Blocks around a bind:this directive. */
const BLOCKS = ['{#if true}T{/if}', '{#if false}{:else if true}T{/if}', '{#if false}{:else}T{/if}', '{#each [1] as x (x)}T{/each}', '{#each [] as x}{x}{:else}T{/each}', '{#await 1}T{/await}', '{#await 1 then x}{x}T{/await}', '{#await 1}x{:catch}T{/await}', '{#key 1}T{/key}', '{#if true}<div><section>T</section></div>{/if}', '{#if true}{#snippet s()}T{/snippet}{@render s()}{/if}', '{#key 1}<B>T</B>{/key}'];
add('update-this-block', [THIS], 'targets of bind:this inside each kind of block, directly, in an element, in a snippet and in a component', runes(["import B from './B.svelte';", ...declare(BLOCKS)], BLOCKS.map((b, i) => b.replace('T', i % 2 ? `<B bind:this={v${i}} />` : `<p bind:this={v${i}}></p>`))));
add('update-this-other', [THIS], 'a target of bind:this outside every block that is also referenced elsewhere in the template; and another binding to a plain variable', runes(['let v, w, u;'], ['<p bind:this={v}>{v}</p>', '<p bind:this={u}></p>', '<input bind:value={w} />']));
add('update-handler', [HANDLER], 'reassigned plain variables that are referenced only inside functions', runes(['let a = 0, b = 0, c = 0, d = 0, e = 0;', 'const f = (g) => g();', 'export const get = () => [a, b, c, d, e];'], ['<button onclick={() => a++}>x</button>', '<button onclick={function () { b = b + 1; }}>x</button>', '<p {@attach () => { c = 1; }}>{f(() => c)}</p>', '<input bind:value={() => d, (v) => (d = v)} />', '<p bind:this={() => e, (v) => (e = v)}></p>', '{#if true}<button onclick={() => (a = 1)}>x</button>{/if}']));

// the performance warnings
const IN = 'new (class {\n\tx = 1;\n})()';
add('perf-inline', [INLINE], 'new expressions with a class expression as the callee, at a function depth greater than 0', '<svelte:options runes={true} />\n\n' + moduleScript(['function m() {\n\treturn new (class {})();\n}', 'const n = () => {\n\treturn new (class A {})(1);\n};', 'class S {\n\tstatic {\n\t\tnew (class {})();\n\t}\n\tk() {\n\t\treturn new (class {})();\n\t}\n}']) + '\n' + component(['const a = new (class {})();', 'if (a) {\n\tnew (class extends Object {})();\n}', 'const b = () => new (class {})();'], ['{new (class {})()}', '<button onclick={() => new (class {})()}>x</button>']));
add('perf-inline-module', [INLINE], 'at the top level of a module script there is no warning: in a block, in a class field, in an arrow function whose body is an expression, and in a default value of a parameter', moduleScript([`const a = ${IN};`, 'if (a) {\n\tnew (class {})();\n}', 'class S {\n\tx = new (class {})();\n}', 'const b = () => new (class {})();', 'function f(x = new (class {})()) {\n\treturn x;\n}']));
add('perf-inline-svelte-module', [INLINE], 'in a Svelte module only the new expression in a function body causes the warning', ['const a = new (class {})();', 'const b = () => new (class {})();', 'export function f() {\n\treturn [new (class {})(), a, b];\n}'].join('\n'), MODULE);
add('perf-inline-other', [INLINE, NESTED], 'class expressions that are not the callee of new, and new expressions with another callee', component(['class C {}', 'const D = class {};', 'const a = [new C(), new D(), class {}, () => class E {}];', 'function f() {\n\tconst F = class {};\n\treturn [new F(), class {}];\n}', 'const b = new (f())(class {});']));
add('perf-inline-ts', [INLINE], 'a class expression in a type assertion', '<script lang="ts">\n\tconst a = new (class {} as any)();\n</script>\n');
add('perf-nested', [NESTED], 'class declarations at a function depth greater than 1 in the instance script and in the template, and greater than 0 in the module script', moduleScript(['function m() {\n\tclass A {}\n}', 'const n = () => {\n\tif (m) {\n\t\tclass B {}\n\t}\n};']) + '\n' + component(['function f() {\n\tclass C {}\n}', 'const g = () => {\n\tclass D {\n\t\tm() {\n\t\t\tclass E {}\n\t\t}\n\t}\n};', 'class S {\n\tstatic {\n\t\tclass F {}\n\t}\n}'], ['<button onclick={() => { class G {} }}>x</button>']));
add('perf-nested-top', [NESTED], 'class declarations at the top level of the scripts, also in a block', moduleScript(['class A {}', '{\n\tclass B {}\n}']) + '\n' + component(['class C {}', 'if (true) {\n\tclass D {}\n}', 'for (const x of []) {\n\tclass E {}\n}']));
add('perf-nested-svelte-module', [NESTED], 'in a Svelte module a class declaration in a top-level function causes no warning, one in a function nested in it does', ['class A {}', 'function f() {\n\tclass B {}\n}', 'const g = () => () => {\n\tclass C {}\n};', 'function h() {\n\treturn () => {\n\t\tclass D {}\n\t};\n}'].join('\n'), MODULE);

// ---- the runtime cases -------------------------------------------------------------------------

/** An evaluation of the assignment with the source text `at`, which is unique in the source.
 *  @typedef {{ at: string, cur?: any, rhs?: any, inProxy?: boolean, binding?: boolean }} Exec
 *  With `binding`, `at` is a `bind:` directive with a member expression, whose own assignment is
 *  evaluated. */
const OBJ = (/** @type {number} */ i) => ({ obj: { i } });
/** Buttons that evaluate one assignment each, on click. @param {string[]} handlers */
const buttons = (handlers) => handlers.map((h) => `<button onclick={${h}}>x</button>`);

/** @type {Array<{ name: string, description: string, dev: boolean, script: string[], template: string[], run: Exec[], files?: Record<string, string>, test: string }>} */
const runs = [];
const CLICK = "\t\tfor (const b of target.querySelectorAll('button')) b.click();\n\t\tflushSync();\n";
const EXEMPT = ['() => { o.a = {}; }', '() => (o.b = {})', '() => (o.c ??= [])', '(e) => (o.d ||= {})', 'function () { o.e = {}; }'];
const CHECKED = ['() => id(o.f = {})', '() => { const x = (o.g = []); }', '() => { return (o.h ??= {}); }', 'function () { return (o.i ||= {}); }'];
/** A component that assigns an object to its bindable prop on click. */
const CHILD = "<script>\n\tlet { x = $bindable() } = $props();\n\texport const unused = 0;\n</script>\n\n<button onclick={() => { x = {}; }}>x</button>\n";
const target = (/** @type {string} */ h) => /** @type {string} */ (h.match(/o\.\w (?:\S?\S?=) (?:\{\}|\[\])/)?.[0]);
runs.push({
	name: 'stale-exempt',
	description: 'objects assigned to properties of a state proxy in expression statements, in the body of the arrow function of an event attribute, and by bindings, never cause assignment_value_stale',
	dev: true,
	script: ["import Child from './Child.svelte';", 'const o = $state({});', 'o.s = {};', 'if (o) o.t = {};', 'o.group = [];'],
	template: [...buttons(EXEMPT), '<svelte:element this={"button"} onclick={() => (o.k = {})}>x</svelte:element>', '<p bind:this={o.p}></p>', '<Child bind:x={o.x} />', '<Child bind:x={() => o.y, (v) => (o.y = v)} />', '<Child bind:x={() => o.z, (v) => { o.z = v; }} />', '<input type="checkbox" value="1" bind:group={o.group} />'],
	run: [...['o.s = {}', 'o.t = {}', ...EXEMPT.map(target), 'o.k = {}', 'o.y = v', 'o.z = v'].map((at, i) => ({ at, cur: 'nullish', rhs: OBJ(i) })), { at: 'bind:this={o.p}', binding: true, cur: 'nullish', rhs: 'truthy' }, { at: 'bind:x={o.x}', binding: true, cur: 'nullish', rhs: OBJ(20) }, { at: 'bind:group={o.group}', binding: true, cur: { proxy: { i: 21 } }, rhs: OBJ(22) }],
	files: { 'Child.svelte': CHILD },
	test: "\t\ttarget.querySelector('input').click();\n" + CLICK
});
runs.push({
	name: 'stale-binding',
	description: 'assignments in the setter of a function binding: as the body of an arrow function they cause no assignment_value_stale; as an argument, as a returned value, in a function in the setter and in a function expression they do',
	dev: true,
	script: ["import Child from './Child.svelte';", 'const id = (x) => x;', 'const o = $state({});'],
	template: ['<Child bind:x={() => 1, (v) => (o.a = v)} />', '<Child bind:x={() => 1, (v) => id((o.b = v))} />', '<Child bind:x={() => 1, (v) => { return (o.c = v); }} />', '<Child bind:x={() => 1, function (v) { return (o.d = v); }} />', '<Child bind:x={() => 1, (v) => id(() => (o.e = v))()} />'],
	run: ['a', 'b', 'c', 'd', 'e'].map((k, i) => ({ at: `o.${k} = v`, cur: 'nullish', rhs: OBJ(i) })),
	files: { 'Child.svelte': CHILD },
	test: CLICK
});
runs.push({
	name: 'stale-checked',
	description: 'the same assignments as an argument, an initializer, a returned value and an operand of a sequence, and a logical assignment to a property that has an object: one warning for each that stores an object',
	dev: true,
	script: ['const id = (x) => x;', 'const o = $state({ m: {}, i: 1 });', 'const plain = { n: 1 };'],
	template: buttons([...CHECKED, '() => id(o.m ??= {})', '() => id(o.r = 1)', '() => id(plain.n = {})', '() => (o.q = {})']),
	run: [...CHECKED.map(target).map((at, i) => ({ at, cur: at.startsWith('o.i') ? 'truthy' : 'nullish', rhs: OBJ(i) })), { at: 'o.m ??= {}', cur: { proxy: { i: 9 } }, rhs: OBJ(10) }, { at: 'o.r = 1', cur: 'nullish', rhs: 'truthy' }, { at: 'plain.n = {}', inProxy: false, cur: 'truthy', rhs: OBJ(11) }, { at: 'o.q = {}', cur: 'nullish', rhs: OBJ(12) }],
	test: CLICK
});

// ---- output ------------------------------------------------------------------------------------

const NOTE = `// Generated by tools/lean-packages/04-state-03.js from the Lean model
// (formal/lean/SvelteStatic/Pkg04State03*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} */
const files = new Map();
let count = 0;
const names = new Set();
const outs = model('pkg-04-state-03', cases.map((c) => inputOf(c.file, c.source)));
cases.forEach((c, i) => {
	if (names.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	names.add(c.name);
	if (outs[i].error) throw new Error(`${c.name}: ${outs[i].error}`);
	const warnings = /** @type {any[]} */ (outs[i].diagnostics).map((d) => d.code);
	files.set(`${c.name}/${c.file}`, c.source);
	if (c.source.includes("'./B.svelte'")) files.set(`${c.name}/B.svelte`, '<p>b</p>\n');
	files.set(
		`${c.name}/test.js`,
		`${NOTE}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: '${warnings.length ? 'compile-warning' : 'compile'}',
	warnings: ${JSON.stringify(warnings)}
});
`
	);
	count++;
});

for (const r of runs) {
	const source = component(r.script, r.template) + '\n';
	// the sources are ASCII, so that an index is a code point offset
	const run = r.run.map((e) => {
		const start = source.indexOf(e.at);
		if (start < 0 || source.indexOf(e.at, start + 1) >= 0) throw new Error(`${r.name}: ${e.at}`);
		const sp = e.binding ? { start: start + e.at.indexOf('{') + 1, stop: start + e.at.length - 1 } : { start, stop: start + e.at.length };
		return { sp, inProxy: e.inProxy ?? true, cur: e.cur, rhs: e.rhs };
	});
	const [out] = model('pkg-04-state-03', [{ ...inputOf('main.svelte', source), dev: r.dev, run }]);
	if (out.error) throw new Error(`${r.name}: ${out.error}`);
	files.set(`${r.name}/main.svelte`, source);
	for (const [f, text] of Object.entries(r.files ?? {})) files.set(`${r.name}/${f}`, text);
	files.set(
		`${r.name}/test.js`,
		`${NOTE}
export default defineTest({
	spec: ${JSON.stringify([STALE, 'state.dev.assignment-value-stale'])},
	description: ${JSON.stringify(`${r.description} (generated from the Lean model; client only)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: ${r.dev} },
	runtimeWarnings: ${JSON.stringify(out.stale.map(() => 'assignment_value_stale'))},

	test({ target, flushSync }) {
${r.test}	}
});
`
	);
	count++;
}

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : []);

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length > 0) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${count} tests to ${path.relative(ROOT, OUT)}`);
}
