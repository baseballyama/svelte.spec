#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-12) for what the compiler accepts and rejects, and with
 * which code (sec-compiler-conformance, sec-extensions), from the Lean model: `svelte-model compile-verdict`
 * (formal/lean/SvelteElements/Pkg00Front12*.lean), which runs `Source.compile` and `compileModule`, the functions that the
 * theorems of the package are about. tools/lean-packages/lib/00-front-12-inputs.js supplies what the model takes as given:
 * the answers of the parsers and the tables; a source text that the model does not accept as the output of a parser
 * stops the script.
 *
 * - accept-*: source texts with the constructs of a part of the language, near the errors of the other tests;
 * - reject-*: one source text for each group of clauses (a constructor of `EarlyErr`, `CheckErr`, `EndTagErr`
 *   or `SyntaxErr` of the package), so that each test catches a group that is not implemented;
 * - extra-*: syntax that other template languages or earlier versions have and that this document does not;
 * - module-*: the same for Svelte modules (`ModErr`).
 *
 * Each case states the code that it expects, or null; a model that gives another result, or a second code, stops
 * the script.
 *
 *   node tools/lean-packages/00-front-12.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { verdicts } from './lib/00-front-12-inputs.js';

const KEY = '00-front-12';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

const ACCEPT = 'conformance.compiler.accept';
const REJECT = 'conformance.compiler.reject';
const CODE = 'conformance.compiler.error-code';
const EXTRA = 'conformance.extensions.no-extra-syntax';

/** @typedef {{ name: string, spec: string[], description: string, source: string, code: string | null, options?: any, module?: boolean }} Case */
/** @type {Case[]} */
const cases = [];
/** @param {string} name @param {string} description @param {string} source @param {any} [options] */
const accept = (name, description, source, options) => cases.push({ name: `accept-${name}`, spec: [ACCEPT], description, source, code: null, options });
/** @param {string} name @param {string} code @param {string} description @param {string} source @param {any} [options] */
const reject = (name, code, description, source, options) => cases.push({ name: `reject-${name}`, spec: [REJECT, CODE], description, source, code, options });
/** @param {string} name @param {string} code @param {string} description @param {string} source */
const extra = (name, code, description, source) => cases.push({ name: `extra-${name}`, spec: [EXTRA, REJECT, CODE], description, source, code });
/** @param {string} name @param {string | null} code @param {string} description @param {string} source @param {any} [options] */
const module = (name, code, description, source, options) =>
	cases.push({ name: `module-${name}`, spec: code ? [REJECT, CODE] : [ACCEPT], description, source, code, options, module: true });
/** The JavaScript text of an options object. @param {any} v @returns {string} */
const show = (v) =>
	typeof v === 'function' ? String(v) : v && typeof v === 'object' ? `{ ${Object.entries(v).map(([k, x]) => `${k}: ${show(x)}`).join(', ')} }` : JSON.stringify(v);
const script = (/** @type {string} */ code, attrs = '') => `<script${attrs}>\n${code.replace(/^(?=.)/gm, '\t')}\n</script>\n\n`;

// ---- accepted components --------------------------------------------------------------------------

accept('blocks', 'Every block, with all its parts, nested', script('let { list = [], p } = $props();') +
	`{#if list.length > 1}<b>1</b>{:else if p}2{:else}3{/if}
{#each list as { a, ...r }, i (a)}{a}{i}{r.b}{:else}none{/each}
{#each { length: 2 }, k}{k}{/each}
{#await p}wait{:then { v }}{v}{:catch e}{e}{/await}
{#await p then v}{v}{/await}
{#key p}{#snippet s(x, y = 1)}{x}{y}{/snippet}{@render s(1)}{/key}
`);
accept('tags', 'Every special tag where it may be', script('let { html, item, f } = $props();') +
	`{@html html}
{#if item}{@const { a, b: [c] } = item}{@const d = a + c}{d}{/if}
{@render f?.(1)}
{@debug html, item}
<p {@attach (n) => {}} {...item} {html}>{/* a comment */ html}</p>
`);
accept('runes', 'Every rune where it may be', script(`let { a, b = $bindable(1), ...rest } = $props();
const id = $props.id();
let s = $state({ x: 1 });
let r = $state.raw([]);
const d = $derived(s.x + 1);
const e = $derived.by(() => s.x);
class C {
	#n = $state(0);
	m = $derived(this.#n);
	constructor() { this.z = $state(1); }
}
$effect.pre(() => { s.x; });
$effect(() => { $inspect(s).with(() => {}); });
export function f() { return [$state.snapshot(s), $effect.tracking(), new C(), r]; }`) + `<p {id}>{a}{b}{d}{e}{rest.x}</p>\n`);
accept('legacy', 'The constructs of legacy mode', script(`import { writable } from 'svelte/store';
export let a = 1;
const s = writable(0);
let n;
$: n = a * 2;
$: ({ q } = { q: n });
let q;
$s += 1;`) + `<button on:click|preventDefault={() => (a += 1)} on:keydown>{a}{$s}{q}</button>
<slot name="x" {n}>text</slot>
<i>{$$props.b}{$$restProps.c}{$$slots.x}</i>
`, { runes: false });
accept('directives', 'Every directive, with modifiers and expressions', script(`import { fade } from 'svelte/transition';
import { flip } from 'svelte/animate';
let v = $state(''), g = $state([]), el = $state(), w = $state(0);
const use = (n, p) => {};`) + `<input bind:value={v} bind:this={el} use:use={1} class:a={v} class:v />
<input type="checkbox" value="1" bind:group={g} />
<div bind:clientWidth={w} style:color="red" style:--x|important={v} in:fade={{ duration: 1 }} out:fade|global></div>
<input bind:value={() => v, (x) => (v = x)} />
{#each g as x (x)}<p animate:flip transition:fade|local>{x}</p>{/each}
`);
accept('special-elements', 'Every special element where it may be', `<svelte:options runes />\n${script('let y = $state(0), tag = $state("p");')}<svelte:window bind:scrollY={y} onkeydown={() => {}} />
<svelte:document onclick={() => {}} />
<svelte:body onclick={() => {}} />
<svelte:head><title>a {y}</title><meta name="a" content="b" /></svelte:head>
<svelte:element this={tag}>x</svelte:element>
<svelte:boundary onerror={() => {}}>a{#snippet failed(e)}{e}{/snippet}</svelte:boundary>
`);
accept('components', 'Components with attributes, snippets, bindings and a member expression as name', script(`import A from './A.svelte';
import * as ns from './ns.js';
let v = $state(0);`) + `<A a="1" {v} bind:value={v} --color="red" onclick={() => {}}>{#snippet head(x)}{x}{/snippet}<p>a</p></A>
<ns.B {...{ a: 1 }} />
`);
accept('html', 'Implicitly closed elements, void elements, comments and character references', `<ul><li>a<li>b</ul>
<p>x<div>y</div>
<table><tbody><tr><td>1<td>2</table>
<!-- a > b --><br><img alt="a &lt; &amp b" src=x>
<textarea>a{1}</textarea><select><option>1<option>2</select>
<svg viewBox="0 0 1 1"><path d="M0 0" /></svg>
`);
accept('typescript', 'TypeScript syntax that is erased', `<script module lang="ts">
	export type T = { a: number };
	export interface I { b: string }
</script>
` + script(`let { a, f }: { a: number; f?: (x: T) => void } = $props();
let s = $state<number>(0);
declare const z: number;
function g<X>(this: void, x: X, y?: number): X { return x as X; }
s = g(1)!;`, ' lang="ts"') + `{#snippet sn<X extends T>(x: X)}{x.a}{/snippet}{@render sn({ a } satisfies T)}{#each [1] as n: number}{n as any}{/each}\n`);
accept('style', 'A style sheet with nesting, global selectors and at-rules', `<p class="a">b</p>

<style>
	@media (min-width: 1px) { .a:not(.b) > :global(.c) { color: red; &:hover { --x: a b; } } }
	:global { .d { color: red } }
	p:nth-child(2n + 1 of .a), :global(p) .a { background: url(data:image/png;base64,a}) }
	@keyframes -global-k { from { top: 0 } 50.5% { top: 1px } }
</style>
`);
accept('warnings', 'Source text that gives warnings only', script('let x = 1;\nfunction f() { x = 2; }') + `<img src="a.png">
<div onclick={f}>{x}</div>
<p is="a-b" />
{#if x} {/if}
<style>.unused { color: red }</style>
`, { runes: true });
accept('names', 'Names that look like those of the errors', script(`let { class: c, 'a-b': d } = $props();
const each = 1, undefined_ = 2;
function state() { let arguments_ = arguments; return arguments_; }`) + `<my-element a:b="1" data-x={each}></my-element><p this="a">{c}{d}{state}{undefined_}</p>{@html '{#unless x}'}{'{:else}'} &#123;:else}\n`);
accept('async', 'await in the script, in the template and in $derived', script('let a = $state(1);\nconst b = await a;\nconst c = $derived(await a);') + `{await b}{#if await c}x{/if}{#each await [a] as x}{x}{/each}\n`, { experimental: { async: true } });

// ---- rejected by the grammar ----------------------------------------------------------------------

reject('syntax-attribute', 'expected_attribute_value', 'An attribute without a value after =', '<p title=>a</p>');
reject('syntax-block', 'block_unclosed', 'An if block that is not closed', '<b>c</b>{#if true}<p>a</p>');
reject('syntax-continuation', 'block_duplicate_clause', 'A second {:else}', '{#if a}1{:else}2{:else}3{/if}');
reject('syntax-declaration', 'declaration_tag_invalid_type', 'A var declaration in a declaration tag', '<p>{var a = 1}</p>');
reject('syntax-close', 'block_unexpected_close', 'A block tag closes a block that is not open', '<p>a</p>{/if}');
reject('syntax-element', 'element_unclosed', 'An element that is not closed', '<div><p>a</p>');
reject('syntax-title', 'block_unclosed', 'A title element of svelte:head that is not closed', '<svelte:head><title>a');
reject('syntax-slot', 'block_unclosed', 'A legacy slot element that is not closed', '<slot>a');
reject('syntax-shadow-slot', 'element_unclosed', 'A slot element of a declarative shadow root that is not closed', '<template shadowrootmode="open"><slot>a');
reject('syntax-expression', 'js_parse_error', 'An expression with a syntax error', '<p>{a +}</p>');
reject('syntax-options', 'unexpected_eof', 'The source text ends in the start tag of svelte:options', '<svelte:options runes');
reject('syntax-pattern', 'js_parse_error', 'A context that is no binding pattern', '{#each [1] as {a.b}}{/each}');
reject('syntax-reserved', 'unexpected_reserved_word', 'A reserved word as the name of a snippet', '{#snippet class()}a{/snippet}');
reject('syntax-reserved-pattern', 'unexpected_reserved_word', 'A reserved word as the context of an each block', '{#each [1] as class}a{/each}');
reject('syntax-identifier', 'expected_identifier', 'A snippet without a name', '{#snippet (a)}a{/snippet}');
reject('syntax-pattern-start', 'expected_pattern', 'A context that begins with a number', '{#each [1] as 1}a{/each}');
reject('syntax-whitespace', 'expected_whitespace', 'No white space after the name of a special tag', '<p>{@html"a"}</p>');
reject('syntax-continuation-other', 'expected_token', 'A continuation tag of another block in an if block', '<p>{#if a}b{:then c}d{/if}</p>');
reject('syntax-attach', 'expected_tag', 'An attach tag where a node is read', '<p>{ @attach (n) => {}}</p>');
reject('syntax-comment-tag', 'js_parse_error', 'A comment as the whole content of an expression tag', '{#if a}b{/* c */}{/if}');
reject('syntax-debug', 'js_parse_error', 'A debug tag whose argument is no expression', '<p>a</p>{@debug +}');
reject('syntax-debug-end', 'js_parse_error', 'The source text ends where the argument of a debug tag is missing', '<p>a</p>{@debug');
reject('syntax-debug-end-brace', 'expected_token', 'The source text ends after the argument of a debug tag', '<p>a</p>{@debug x');
reject('syntax-script', 'js_parse_error', 'A script that is not a module', script('let a = 1;\nlet a = 2;'));
reject('syntax-self-closing', 'expected_token', 'The } of an attribute value is absent before />', '<input value={a />');
reject('syntax-style', 'css_expected_identifier', 'A class selector without a name', '<p>a</p>\n\n<style>\n\t. { color: red }\n</style>');
reject('syntax-token', 'expected_token', 'Two expressions in one tag', '<p>{a b}</p>');
reject('syntax-typescript', 'js_parse_error', 'TypeScript syntax without lang="ts"', '{#each [1] as n: number}{n}{/each}');
reject('syntax-void', 'void_element_invalid_content', 'An end tag of a void element', '<p>a<br></br></p>');
reject('end-tag', 'element_invalid_closing_tag', 'An end tag without a start tag', '<div>a</span></div>');
reject('end-tag-autoclosed', 'element_invalid_closing_tag_autoclosed', 'The end tag of an element that another element closed', '<div><p>a<div>b</div></p></div>');
reject('end-tag-slot', 'element_invalid_closing_tag', 'An end tag that would close a legacy slot element', '<div><slot>a</div>', { runes: false });

// ---- early errors ----------------------------------------------------------------------------------

reject('animation', 'animation_missing_key', 'An animation in an each block without a key', script("import { flip } from 'svelte/animate';") + '{#each [1] as x}<p animate:flip>{x}</p>{/each}');
reject('assignment', 'constant_assignment', 'An assignment to an import in the template', script("import a from './a.js';") + '<button onclick={() => (a = 1)}>b</button>');
reject('async', 'experimental_async', 'await in the template without the option', '<p>{await 1}</p>', { runes: true });
reject('attribute-duplicate', 'attribute_duplicate', 'Two attributes with one name, with others in between', script('let v = $state(1);') + '<input class="a" title="1" class="b" value={v} />');
reject('attribute-name', 'attribute_invalid_name', 'An attribute name that begins with a digit', '<p 1a="b">c</p>');
reject('attribute-sequence', 'attribute_unquoted_sequence', 'An unquoted sequence in runes mode', '<p title=a{1}>c</p>', { runes: true });
reject('bind-expression', 'bind_invalid_expression', 'A binding to a call', script('let f;') + '<input bind:value={f()} />');
reject('bind-target', 'bind_invalid_target', 'A binding of an element that does not have it', script('let v;') + '<p bind:value={v}></p>');
reject('class-field', 'state_field_duplicate', 'A state field that is declared twice', script('class C {\n\ta = $state(0);\n\tconstructor() { this.a = $state(1); }\n}'));
reject('compile-option', 'options_unrecognised', 'An unknown compile option', '<p>a</p>', { nope: true });
reject('component-attribute', 'component_invalid_directive', 'A directive of elements on a component', script("import A from './A.svelte';") + '<A class:a={true} />');
reject('const-placement', 'const_tag_invalid_placement', '{@const} at the top level', '{@const a = 1}');
reject('const-cycle', 'const_tag_cycle', 'Two const tags that depend on each other', '{#if true}{@const a = b}{@const b = a}{a}{/if}');
reject('directive-value', 'directive_invalid_value', 'A text as the value of a directive', script('const u = () => {};') + '<p use:u="a">b</p>');
reject('each-assignment', 'each_item_invalid_assignment', 'An assignment to an each item in runes mode', '{#each [1] as x}<button onclick={() => (x = 2)}>{x}</button>{/each}', { runes: true });
reject('event', 'mixed_event_handler_syntaxes', 'An event attribute and an on: directive', script('let a = 1;') + '<button onclick={() => a} on:keydown={() => a}>b</button>', { runes: false });
reject('export-state', 'state_invalid_export', 'An exported state that is reassigned', script('export let a = $state(0);\na = 1;', ' module'));
reject('import', 'import_svelte_internal_forbidden', 'An import from svelte/internal in runes mode', script("import { a } from 'svelte/internal/client';\na;"), { runes: true });
reject('mode', 'legacy_export_invalid', 'export let in runes mode', script('export let a = 1;'), { runes: true });
reject('name', 'dollar_prefix_invalid', 'A declaration whose name starts with $', script('let $a = 1;'));
reject('option-attribute', 'svelte_options_invalid_tagname', 'A tag name without a hyphen', '<svelte:options customElement="abc" />', { customElement: true });
reject('placement', 'node_invalid_placement', 'An element that the HTML parser moves', '<table><tr><td><p>a</p></td></tr><div>b</div></table>');
reject('props', 'props_illegal_name', 'A property that starts with $$', script('let { $$a: b } = $props();'));
reject('render', 'render_tag_invalid_call_expression', 'A render tag with a call of bind', script('let { f } = $props();') + '{@render f.bind(1)}');
reject('renderer', 'incompatible_with_custom_renderer', 'A transition in a component for a custom renderer', script("import { fade } from 'svelte/transition';") + '<p transition:fade>a</p>', { runes: true, experimental: { customRenderer: () => './renderer.js' } });
reject('rune-arguments', 'rune_invalid_arguments_length', '$derived without an argument', script('const a = $derived();'));
reject('rune-name', 'rune_invalid_name', 'A rune that does not exist', script('$state.deep(1);'));
reject('rune-placement', 'state_invalid_placement', '$state in an expression', script('let a = 1 + $state(0);'));
reject('rune-parentheses', 'rune_missing_parentheses', '$state without a call', script('let a = $state;'));
reject('script-duplicate', 'script_duplicate', 'Two instance scripts', script('let a;') + script('let b;'));
reject('slot', 'slot_snippet_conflict', 'A slot and a render tag', script('export let f;') + '<slot />{@render f()}', { runes: false });
reject('snippet', 'snippet_shadowing_prop', 'A snippet and an attribute of one name', script("import A from './A.svelte';") + '<A a="1">{#snippet a()}b{/snippet}</A>');
reject('special-place', 'svelte_meta_invalid_placement', 'svelte:window in an element', '<div><svelte:window /></div>');
reject('special-twice', 'svelte_meta_duplicate', 'Two svelte:body elements', '<svelte:body /><svelte:body />');
reject('store', 'store_invalid_scoped_subscription', 'A subscription to a store of an inner scope', script('function f(a) { return $a; }'));
reject('style-global', 'css_global_block_invalid_list', 'A :global block in a selector list', '<p>a</p>\n\n<style>\n\t:global, p { b { color: red } }\n</style>');
reject('style-nesting', 'css_nesting_selector_invalid_placement', '& at the top level of a style sheet', '<p>a</p>\n\n<style>\n\t& p { color: red }\n</style>');
reject('transition', 'transition_conflict', 'transition: and in: on one element', script("import { fade } from 'svelte/transition';") + '<p transition:fade in:fade>a</p>');
reject('typescript', 'typescript_invalid_feature', 'An enum', script('enum E { a }', ' lang="ts"'));

// ---- syntax that this document does not have --------------------------------------------------------

extra('unless', 'expected_block_type', 'The example of the requirement', '{#unless x}a{/unless}');
extra('switch', 'expected_block_type', 'A switch block inside an each block', '{#each [1] as x}{#switch x}{/switch}{/each}');
extra('elseif', 'block_invalid_elseif', '{:elseif} as one word', '{#if a}1{:elseif b}2{/if}');
extra('tag', 'expected_tag', 'A special tag that does not exist', '<p>{@raw a}</p>');
extra('element', 'svelte_meta_invalid_tag', 'A svelte: element that does not exist', '<svelte:portal>a</svelte:portal>');
extra('modifier', 'event_handler_invalid_modifier', 'An event modifier that does not exist', '<button on:click|debounce={() => {}}>a</button>');
extra('shorthand', 'attribute_empty_shorthand', 'An empty shorthand attribute', '<p {}>a</p>');
extra('double-braces', 'js_parse_error', 'Double braces around an expression with an operator', '<p>{{ a + 1 }}</p>');
extra('each-of', 'expected_token', 'of instead of as in an each block', '{#each x of [1]}{x}{/each}');
extra('generic', 'js_parse_error', 'JSX in an expression', '<p>{a && <b>c</b>}</p>');

// ---- Svelte modules --------------------------------------------------------------------------------

module('accept', null, 'Runes, classes, exports and stores that are not subscribed', `import { writable } from 'svelte/store';
export const s = writable(0);
export const o = $state({ a: 1 });
export class C {
	#a = $state(0);
	b = $derived(this.#a + 1);
	constructor() { this.c = $state(1); }
}
export function f() {
	let n = $state(0);
	$effect(() => { n += 1; });
	return function () { return arguments.length + n; };
}
export default 1;
`);
module('async', null, 'await in $derived with the option', 'export const a = async () => { const b = $derived(await 1); return b; };\n', { experimental: { async: true } });
module('syntax', 'js_parse_error', 'Markup in a module', 'export const a = 1;\n<p>a</p>\n');
module('typescript', 'js_parse_error', 'A type annotation in the input of the module compiler', 'export const a: number = 1;\n');
module('subscription', 'store_invalid_subscription_module', 'A store subscription', "import { s } from './s.js';\nexport const a = () => $s;\n");
module('name', 'dollar_binding_invalid', 'A declaration of $', 'const $ = 1;\nexport { $ };\n');
module('rune', 'rune_invalid_name', 'A rune that does not exist', 'export const a = $state.deep(1);\n');
module('placement', 'props_invalid_placement', '$props in a module', 'const { a } = $props();\nexport { a };\n');
module('export', 'derived_invalid_export', 'An exported derived', 'export const a = $derived(1);\n');
module('assignment', 'constant_assignment', 'An assignment to a constant', 'const a = 1;\nexport const f = () => { a = 2; };\n');
module('field', 'state_field_invalid_assignment', 'An assignment before the declaration of the state field', 'export class C {\n\tconstructor() {\n\t\tthis.a = 1;\n\t\tthis.a = $state(0);\n\t}\n}\n');
module('import', 'import_svelte_internal_forbidden', 'An import from svelte/internal', "import 'svelte/internal';\n");
module('arguments', 'invalid_arguments_usage', 'arguments at the top level', 'export const a = [arguments];\n');
module('option', 'options_invalid_value', 'A compile option with a value of another type', 'export const a = 1;\n', { warningFilter: 'a' });

// ---- the tests -------------------------------------------------------------------------------------

const seen = new Set();
for (const c of cases) {
	if (seen.has(c.name)) throw new Error(`two cases have the name ${c.name}`);
	seen.add(c.name);
}
const out = await verdicts(cases);
/** @type {string[]} */
const wrong = [];
/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, i) => {
	const o = out[i];
	const codes = [...new Set(o.codes ?? [])];
	if (o.error) return void wrong.push(`${c.name}: ${o.error}`);
	if (o.accepted !== (c.code === null) || codes.length > 1 || (c.code !== null && o.code !== c.code))
		return void wrong.push(`${c.name}: expected ${c.code ?? 'no error'}, and the model gives ${codes.join(', ') || 'no error'}`);
	const fields = [
		`spec: ${JSON.stringify(c.spec)}`,
		`description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)}`,
		`kind: '${c.code === null ? 'compile' : 'compile-error'}'`
	];
	if (c.options) fields.push(`compileOptions: ${show(c.options)}`);
	if (c.code !== null) fields.push(`error: { code: ${JSON.stringify(o.code)} }`);
	files.set(`${c.name}/${c.module ? 'main.svelte.js' : 'main.svelte'}`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the compiler\n` +
			'// (formal/lean/SvelteElements/Pkg00Front12Compile.lean, Annex D.12). Do not edit: regenerate.\n' +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${fields.map((f) => `\t${f}`).join(',\n')}\n});\n`
	);
});
if (wrong.length) throw new Error(wrong.join('\n'));

// ---- the files -------------------------------------------------------------------------------------

/** @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? list(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = list(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/'));
const surplus = present.filter((f) => !files.has(f));
if (check) {
	const bad = surplus.map((f) => `${f}: extra`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) bad.push(`${f}: missing`);
		else if (fs.readFileSync(p, 'utf8') !== text) bad.push(`${f}: different`);
	}
	if (bad.length) {
		console.error(bad.join('\n'));
		process.exit(1);
	}
} else {
	for (const f of surplus) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`90-formal-pkg-${KEY}: ${cases.length} tests`);
