#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-05) for the scope of the
 * accessibility diagnostics and what suppresses them (sec-a11y-diagnostics, sec-a11y-applicability), the
 * work package 92-annex-c-diagnostics-05, from the Lean models (Annex D):
 *
 * - ignore-*: the `svelte-ignore` comments that apply to a checked element, in every kind of fragment, and
 *   the `figure` example (a11y.ignore);
 * - element-*: the checks of `svelte:element` (a11y.scope.svelte-element);
 * - renderer-*: the results of ComponentRendererModule (a11y.scope.custom-renderer);
 * - options-*: one component with many warnings and different compile options, and comments whose codes are
 *   written with dashes (a11y.mode-independent);
 * - filter-*: `warningFilter` functions (a11y.warning-filter);
 * - run-*: programs with accessibility warnings, rendered on the client, rendered on the server, hydrated
 *   and updated (a11y.warning-only). Each program is there three times: `reported`, with ordinary
 *   comments and no filter; `filtered`, the same source text with a `warningFilter` that rejects every
 *   code of the clause; and `ignored`, with `svelte-ignore` comments in the place of the others. The
 *   script requires that the model gives the three the same DOM, as `warning_only` and
 *   `outcome_silence` say, and that only `reported` has accessibility warnings.
 *
 * The warnings of the first five groups are those of `svelte-model check-ignores` (`checkIgnores`), and
 * the last group is `svelte-model compile-run` (`outcome`,
 * formal/lean/SvelteSSR/Pkg92AnnexCDiagnostics05.lean), which runs `checkIgnores` too. A test compares the
 * multiset of the codes, which does not say which element is reported; so the lines of a case of the
 * groups `ignore` and `element` that the model reports, each alone, are in another test
 * (`*-reported`) than those that it does not (`*-accepted`). No `svelte:element` is reported for the name
 * that its `this` attribute has, so `element-names` has the second one only.
 *
 * The script requires that `check-unified`, which the theorems `ignore`, `mode_independent` and
 * `warning_filter` are about, gives the same accessibility warnings at the same elements for every case.
 *
 * Not generated: a renderer module whose name is the empty String (Annex E), and comments among the
 * children of a component before a node other than an element (sec-annex-f-ignore-component-children).
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { a11yExtras } from '../lean-check/a11y.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { filteredBy, rekey, run } from '../lean-check/unified-run.js';
import { jsFacts } from '../lean-check/js-facts.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const KEY = '92-annex-c-diagnostics-05';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const FILENAME = 'main.svelte';
const check = process.argv.includes('--check');

/** The warning codes of Annex C, which a `warningFilter` is asked for. */
const CATALOGUE = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8');
const CODES = [...new Set([...CATALOGUE.matchAll(/^\| `(\w+)` \|/gm)].map((m) => m[1]))];
if (CODES.length < 300) throw new Error('the catalogue of Annex C is not read');

const IGNORE = 'a11y.ignore';
const ELEMENT = 'a11y.scope.svelte-element';
const RENDERER = 'a11y.scope.custom-renderer';
const INDEPENDENT = 'a11y.mode-independent';
const FILTER = 'a11y.warning-filter';
const ONLY = 'a11y.warning-only';

/** @param {string} code */
const isA11y = (code) => code.startsWith('a11y_');

// ---- the cases of the compiler ------------------------------------------------------------------
/** `options` is the source text of the compile options. @typedef {{ name: string, spec: string[], description: string, source: string, options: string, some?: boolean, server?: boolean }} Case */
/** @type {Case[]} */
const cases = [];
/** Cases whose lines are split by the answer of the model for each line alone.
 * @type {Array<{ name: string, spec: string[], description: string, script: string, lines: string[] }>} */
const split = [];
let snippets = 0;
const PROPS = '<script>\n\tlet { x, tag, C, f } = $props();\n</script>\n\n';

// a11y.ignore
const IMG = '<img src="a">';
const C = '<!-- svelte-ignore a11y_missing_attribute -->';
/** Nodes with one or more fragments; `@` is the content of one of them. */
const FRAGMENTS = ['{#if x}@{/if}', '{#if x}x{:else if tag}@{/if}', '{#if x}x{:else}@{/if}', '{#each x as y}@{/each}', '{#each x as y}x{:else}@{/each}', '{#await x}@{/await}', '{#await x then y}@{/await}', '{#await x}x{:then y}@{/await}', '{#await x}x{:catch}@{/await}', '{#key x}@{/key}', '{#snippet s()}@{/snippet}', '<C>@</C>', '<svelte:boundary>@</svelte:boundary>', '<svelte:element this={tag}>@</svelte:element>', '<div><p>@</p></div>', '<svg><g>@</g></svg>'];
split.push({
	name: 'ignore-fragments',
	spec: [IGNORE],
	description: 'an img after a comment that ignores its code: the comment before a node applies to every fragment in it, and one inside a fragment to the next element of that fragment only',
	script: PROPS,
	lines: [
		...FRAGMENTS.flatMap((p) => [`${C}${p.replace('@', IMG)}`, `${p.replace('@', `${C} x ${IMG}`)}`, `${p.replace('@', C)}${IMG}`]),
		// another branch of the same block
		`{#if x}${C}{:else}${IMG}{/if}`, `{#if x}${C}<b></b>{:else if tag}${IMG}{/if}`, `{#each x as y}${C}{:else}${IMG}{/each}`, `{#await x}${C}{:then}${IMG}{/await}`, `{#await x}x{:then}${C}{:catch}${IMG}{/await}`,
		// a comment before another node of the fragment, after the element, and inside it
		`${C}<b></b>${IMG}`, `${C}{x}${IMG}`, `${IMG}${C}`, `<h1>${C}</h1>${IMG}`, `<svelte:element this={tag}>${C}</svelte:element>${IMG}`
	]
});
split.push({
	name: 'ignore-codes',
	spec: [IGNORE],
	description: 'the comment names the code of the warning or another one, whatever attribute or element the warning is about',
	script: PROPS,
	lines: [
		`<!-- svelte-ignore a11y_hidden -->${IMG}`, `<!-- svelte-ignore a11y_hidden, a11y_missing_attribute -->${IMG}`, `<!-- svelte-ignore a11y_hidden -->\n${C}\n${IMG}`,
		'<!-- svelte-ignore a11y_accesskey -->\n<p accesskey="a" tabindex="5"></p>', '<!-- svelte-ignore a11y_accesskey, a11y_positive_tabindex, a11y_no_noninteractive_tabindex -->\n<p accesskey="a" tabindex="5"></p>',
		'<!-- svelte-ignore a11y_misplaced_scope -->\n<svelte:element this={tag} accesskey="a"></svelte:element>', '<!-- svelte-ignore a11y_accesskey -->\n<svelte:element this={tag} accesskey="a"></svelte:element>',
		// a comment of the JavaScript in the attribute that the warning is about does not apply to the element
		'<p accesskey={/* svelte-ignore a11y_accesskey */ x}></p>', '<p onmouseover={/* svelte-ignore a11y_mouse_events_have_key_events, a11y_no_static_element_interactions */ f}></p>'
	]
});
for (const [name, between, note] of [
	['script', '<script>\n\tlet x = 1;\n</script>', 'a script element'],
	['style', '<style>\n\timg { color: red; }\n</style>', 'the style element'],
	['options', '<svelte:options runes />', 'the svelte:options element']
])
	cases.push({ name: `ignore-over-${name}`, spec: [IGNORE], description: `${note} is not a node of the root fragment: a comment before it applies to the img after it, and not to the second one`, source: `${C}\n${between}\n\n${IMG}\n${IMG}\n`, options: '{ runes: true }', some: true });
for (const [name, where, source] of [
	['outside', 'before svelte:head applies to its content, and not to the img after it', `${C}\n<svelte:head>${IMG}${IMG}</svelte:head>\n${IMG}\n`],
	['inside', 'in svelte:head applies to the next img in it only', `<svelte:head>${C}${IMG}${IMG}</svelte:head>\n${IMG}\n`]
])
	cases.push({ name: `ignore-head-${name}`, spec: [IGNORE], description: `a comment ${where}`, source, options: '{ runes: true }', some: true });
const CAP = '<figcaption>c</figcaption>';
const FC = '<!-- svelte-ignore a11y_figcaption_index -->';
const FP = '<!-- svelte-ignore a11y_figcaption_parent -->';
split.push({
	name: 'ignore-figure',
	spec: [IGNORE, 'a11y.figcaption-index'],
	description: 'a11y_figcaption_index results from the checks of the figure element: a comment before the figure or around it suppresses it, and one inside the figure does not; a11y_figcaption_parent results from those of the figcaption',
	script: PROPS,
	lines: [`${FC}<figure>x${CAP}x</figure>`, `<figure>x${FC}${CAP}x</figure>`, `<figure>${FC}<b></b>${CAP}x</figure>`, `${FC}<div><figure>x${CAP}x</figure></div>`, `${FC}<p></p><figure>x${CAP}x</figure>`, `${FP}<figure>x${CAP}x</figure>`, `<div>${FP}${CAP}</div>`, `${FP}<div><b></b>${CAP}</div>`, `<div>${FP}<b></b>${CAP}</div>`]
});

// a11y.scope.svelte-element
/** Elements with a warning that depends on their name, without the closing tag. */
const NAMED = ['img src="a"', 'a href="#"', 'a', 'button', 'h1', 'label', 'iframe', 'area', 'object', 'html', 'marquee', 'blink', 'video src="v"', 'li role="listitem"', 'img role="button" alt="a"', 'input type="image"', 'input autocomplete="bogus"', 'figcaption', 'meta aria-hidden="true"', 'h2 aria-hidden="true"', 'p role="button"', 'ul role="tab"', 'input aria-level="1"'];
/** Attributes that are checked in the same way for every element. */
const COMMON = ['accesskey="a"', 'autofocus', 'tabindex="1"', 'tabindex="0"', 'aria-foo="a"', 'aria-hidden="yes"', 'aria-level="a"', 'aria-pressed="a"', 'role="foo"', 'role="range"', 'role="none none"', 'role="heading"', 'role="listitem" aria-level="1"', 'role="alert" aria-checked="true"', 'aria-activedescendant="a"', 'scope="row"', 'role="checkbox"', 'onclick={f}', 'role="button" onclick={f}', 'role="article" onclick={f}', 'onmouseover={f}', 'onmouseout={f}', 'onmousedown={f}', 'contenteditable="true" tabindex="0"', 'role="button" tabindex="0" onclick={f} onkeydown={f}'];
/** @param {string} t */
const dynamic = (t) => {
	const [name, ...rest] = t.split(' ');
	return `<svelte:element this={'${name}'} ${rest.join(' ')}></svelte:element>`.replace(' >', '>');
};
split.push({
	name: 'element-names',
	spec: [ELEMENT],
	description: 'a svelte:element whose this attribute is the name of an element with a rule of its own: the tag name of the checks is svelte:element',
	script: PROPS,
	lines: NAMED.map(dynamic).concat(['<svelte:element this="img" src="a"></svelte:element>', "<svelte:element this={x ? 'img' : 'a'} href=\"#\"></svelte:element>", '<svelte:element this={"figure"}>x<figcaption>c</figcaption>x</svelte:element>', '<svelte:element this={"label"}>x</svelte:element>'])
});
split.push({
	name: 'element-attributes',
	spec: [ELEMENT],
	description: 'the attributes and handlers of a svelte:element, with the rules that are not for dynamic elements',
	script: PROPS,
	lines: COMMON.map((a) => `<svelte:element this={tag} ${a}></svelte:element>`).concat(['<svelte:element this={"div"} aria-activedescendant="a" scope="row" tabindex="0"></svelte:element>', '<svg><svelte:element this={"image"} accesskey="a"></svelte:element></svg>'])
});

// a11y.scope.custom-renderer
const MANY = `${IMG}\n<p accesskey="a" tabindex="5"></p>\n{#if true}<svelte:element this={'b'} role="foo"></svelte:element><a href="#">x</a>{/if}\n<marquee>x</marquee>\n<h1></h1>\n`;
/** @param {string} name @param {string} description @param {string} value @param {string} [attribute] */
const renderer = (name, description, value, attribute) =>
	cases.push({ name: `renderer-${name}`, spec: [RENDERER], description, source: `${attribute ? `<svelte:options ${attribute} />\n` : ''}${MANY}`, options: value && `{ experimental: { customRenderer: ${value} } }` });
renderer('string', 'the option names a renderer module: no check', "'my-renderer'");
renderer('function', 'a function that returns the name of a renderer module: no check', "() => 'my-renderer'");
renderer('function-null', 'a function that returns null: the component renders to the DOM', '() => null');
renderer('true', 'the option is true: the component renders to the DOM', 'true');
renderer('attribute', 'the option is true and the attribute names a renderer module: no check', 'true', 'customRenderer="my-renderer"');
renderer('attribute-string', 'a function returns null and the attribute names a renderer module in braces: no check', '() => null', "customRenderer={'my-renderer'}");
renderer('attribute-null', 'customRenderer={null} overrides an option that names a renderer module', "'my-renderer'", 'customRenderer={null}');

// a11y.mode-independent
const MIXED = `<script>\n\tlet n = 1;\n\tconst f = () => {};\n</script>\n\n${MANY}<div onclick={f}>{n}</div>\n<label>x</label>\n<button></button>\n<ul role="tab"></ul>\n<figure>x<figcaption>c</figcaption>x</figure>\n<input type="text" autocomplete="bogus" aria-checked="a">\n`;
for (const [name, options] of Object.entries({
	default: '',
	runes: '{ runes: true }',
	legacy: '{ runes: false }',
	dev: '{ dev: true }',
	async: '{ runes: true, experimental: { async: true } }',
	'custom-element': '{ customElement: true }',
	output: "{ css: 'injected', fragments: 'tree', preserveComments: true, preserveWhitespace: true, discloseVersion: false }",
	namespace: "{ namespace: 'svg' }"
}))
	cases.push({ name: `options-${name}`, spec: [INDEPENDENT], description: `the warnings of one component ${options ? `with the compile options ${options}` : 'without compile options'}`, source: MIXED, options, some: true });
// the harness checks the warnings of the compilation for the client, but those for the server in a test with the mode `server` only
cases.push({ name: 'options-server', spec: [INDEPENDENT], description: 'the warnings of the same component when it is compiled for the server', source: MIXED, options: '', some: true, server: true });
for (const runes of [true, false])
	cases.push({
		name: `options-dashes-${runes ? 'runes' : 'legacy'}`,
		spec: [INDEPENDENT, IGNORE],
		description: `comments with the codes written with dashes and with underscores in ${runes ? 'runes' : 'legacy'} mode`,
		source: `<!-- svelte-ignore a11y-missing-attribute -->\n${IMG}\n${C}\n${IMG}\n<!-- svelte-ignore a11y-accesskey, a11y-positive-tabindex, a11y-no-noninteractive-tabindex -->\n<p accesskey="a" tabindex="5"></p>\n<!-- svelte-ignore a11y_distracting_elements -->\n<marquee>x</marquee>\n`,
		options: `{ runes: ${runes} }`
	});

// a11y.warning-filter
const OTHERS = `<script>\n\timport C from './C.svelte';\n\tlet n = $state(1);\n</script>\n\n<C a="{n}" />\n{#if n} {/if}\n<p is="a-b">x</p>\n${MANY}${IMG}\n`;
for (const [name, description, filter] of [
	['none', 'a warningFilter that returns true for every warning', '() => true'],
	['one', 'a warningFilter that rejects one accessibility code, reported twice', "(w) => w.code !== 'a11y_missing_attribute'"],
	['others', 'a warningFilter that rejects the codes that are not of the clause', "(w) => w.code.startsWith('a11y_')"],
	['falsy', 'a warningFilter that returns another falsy value than false for the codes of the clause', "(w) => (w.code === 'a11y_accesskey' ? undefined : w.code.startsWith('a11y_') ? 0 : 'yes')"],
	['all', 'a warningFilter that rejects every code of the clause: the other warnings are reported', "(w) => !w.code.startsWith('a11y_')"]
])
	cases.push({ name: `filter-${name}`, spec: [FILTER], description, source: OTHERS, options: `{ warningFilter: ${filter} }`, some: true });

// ---- the programs of a11y.warning-only ----------------------------------------------------------------
/** `@code, code@` is a comment: an ordinary one, or one that ignores the codes.
 * @type {Array<{ name: string, description: string, state: Record<string, string>[], sources: Record<string, string>, props?: Record<string, string[]>, legacy?: boolean }>} */
const programs = [
	{
		name: 'attributes',
		description: 'attributes and text',
		state: [{ n: "'5'", s: "'a'", u: 'null' }, { n: "'7'", s: "'b c'", u: "'true'" }],
		sources: {
			main: '@a11y_accesskey, a11y_positive_tabindex, a11y_no_noninteractive_tabindex@\n<p accesskey={s} tabindex={n} aria-hidden={u}>{s}<b accesskey="k" tabindex="5">{n}</b></p>\n@a11y_missing_attribute@\n<img title={s} class="i {s}">\n@a11y_invalid_attribute, a11y_consider_explicit_label, a11y_unknown_aria_attribute@\n<a href="#" aria-foo={u}></a>\n@a11y_unknown_role@\n<i role="foo" style:width="{n}px">x</i>\n@a11y_missing_content@\n<h1></h1>'
		}
	},
	{
		name: 'blocks',
		description: 'elements in blocks that are created and removed by the update',
		state: [{ n: '1', xs: '[1, 2, 3]', t: 'true' }, { n: '2', xs: '[3, 1]', t: 'false' }],
		sources: {
			main: '{#if t}\n\t@a11y_distracting_elements@\n\t<marquee>{n}</marquee>\n{:else}\n\t@a11y_missing_attribute@\n\t<img title="t{n}">\n{/if}\n@a11y_accesskey@\n{#each xs as x (x)}<li accesskey="a">{x}</li>{:else}<b accesskey="b">none</b>{/each}\n@a11y_figcaption_index@\n<figure>x{#key n}<b>{n}</b>{/key}<figcaption>c</figcaption>x</figure>\n{#snippet r(a)}@a11y_label_has_associated_control@<label>{a}</label>{/snippet}\n{@render r(n)}'
		}
	},
	{
		name: 'dynamic',
		description: 'svelte:element and an element with handlers',
		state: [{ tag: "'i'", n: '1' }, { tag: "'b'", n: '2' }],
		sources: {
			main: '@a11y_accesskey, a11y_unknown_role@\n<svelte:element this={tag} accesskey="a" role="foo">{n}</svelte:element>\n@a11y_click_events_have_key_events, a11y_no_static_element_interactions@\n<div onclick={H(\'a\')}>{n}</div>\n@a11y_consider_explicit_label@<button title={null}></button>'
		}
	},
	{
		name: 'component',
		description: 'a component that also has warnings, and other warnings of the parent',
		state: [{ n: '1' }, { n: '2' }],
		sources: {
			main: '@a11y_missing_attribute@\n<Child a={n}><img title="c{n}"></Child>\n<Child a="{n}" />',
			Child: '@a11y_no_redundant_roles, a11y_accesskey@\n<ul role="list" accesskey="k{a}"><li>{a}</li></ul>\n{@render children?.()}'
		},
		props: { Child: ['a', 'children'] }
	},
	{
		name: 'legacy',
		description: 'a component in legacy mode, whose comments write the codes with dashes',
		legacy: true,
		state: [{ n: '1', s: "'a'", t: 'true' }, { n: '2', s: "'b'", t: 'false' }],
		sources: {
			main: '@a11y-accesskey a11y-positive-tabindex a11y-no-noninteractive-tabindex@\n<p accesskey={s} tabindex="5">{n}</p>\n{#if t}@a11y-missing-attribute@<img title={s}>{:else}@a11y-distracting-elements@<marquee>{n}</marquee>{/if}\n@a11y-unknown-role@\n<i role="foo" class={s}>{s}</i>'
		}
	}
];
const VARIANTS = /** @type {const} */ (['reported', 'filtered', 'ignored']);
const SILENCE = "{ warningFilter: (w) => !w.code.startsWith('a11y_') }";
/** The source text of a component of a program. @param {(typeof programs)[number]} p @param {string} name @param {string} variant */
const programSource = (p, name, variant) => {
	const template = p.sources[name].replace(/@([a-z][a-z0-9_, -]*)@/g, (_, codes) => `<!-- ${variant === 'ignored' ? 'svelte-ignore' : 'about'} ${codes} -->`);
	if (name !== 'main') return `<script>\n\tlet { ${(p.props?.[name] ?? []).join(', ')} } = $props();\n</script>\n\n${template}\n`;
	const [first, second] = p.state;
	return [
		'<script>',
		...Object.keys(p.sources).filter((k) => k !== 'main').map((k) => `\timport ${k} from './${k}.svelte';`),
		...(p.sources.main.includes('H(') ? ['\tconst H = (label) => () => label;'] : []),
		...Object.entries(first).map(([k, v]) => `\tlet ${k} = ${p.legacy ? v : `$state(${v})`};`),
		`\texport function next() {\n${Object.entries(second).map(([k, v]) => `\t\t${k} = ${v};`).join('\n')}\n\t}`,
		'</script>',
		'',
		template,
		''
	].join('\n');
};

// ---- the model ----------------------------------------------------------------------------------------
/** The value of the source text of an options object. @param {string} text */
const optionsOf = (text) => (text ? new Function(`return (${text});`)() : {});
/** The inputs of `check-ignores`. @param {Array<{ source: string, options: string }>} list @returns {Promise<any[]>} */
async function inputsOf(list) {
	const options = list.map((c) => optionsOf(c.options));
	const convs = list.map((c, k) => convert(c.source, options[k]));
	const items = list.map((c, k) => {
		const item = astItem(c.source, { fragments: convs[k].syntax.fragments });
		return { ...item, declarations: declarations(c.source, item) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	return list.map((c, k) => {
		if (!asts[k].ok) throw new Error(`the model does not parse ${JSON.stringify(c.source)}: ${JSON.stringify(asts[k].error)}`);
		const component = asts[k].component;
		const rk = rekey(component, convs[k].syntax, convs[k].static);
		const input = codesInput({ ...convs[k], component, syntax: rk.syntax, static: rk.static }, c.source, options[k], { filename: FILENAME, warnings: CODES });
		const { renderer, text } = a11yExtras(input.component, options[k], []);
		return { ...input, es: extInput(input, c.source).es, renderer, text, filtered: filteredBy(options[k], CODES, FILENAME), side: sideTable(c.source), js: jsFacts(c.source) };
	});
}
/** The sorted codes of diagnostics, none of which is an error. @param {any[]} diagnostics @param {string} at @returns {string[]} */
function warningsOf(diagnostics, at) {
	const errors = diagnostics.filter((d) => d.severity === 'error');
	if (errors.length) throw new Error(`${at}: the model reports ${JSON.stringify(errors)}`);
	return diagnostics.map((d) => d.code).sort();
}
/**
 * The theorems `ignore`, `mode_independent` and `warning_filter` are about `a11yCheck` and `unifiedLate`
 * (`check-unified`), in which a comment applies to an element by its place in the template; `checkIgnores`
 * decides it from the spans. Both must give the same accessibility warnings at the same elements.
 * @param {any[]} inputs @param {any[]} diagnostics @param {Array<{ source: string }>} list
 */
function agree(inputs, diagnostics, list) {
	const places = (/** @type {any[]} */ ds) => JSON.stringify(ds.filter((d) => isA11y(d.code)).map((d) => `${d.code} ${JSON.stringify(d.span)}`).sort());
	run('check-unified', inputs).forEach((/** @type {any} */ o, /** @type {number} */ k) => {
		if (o.error || places(o.diagnostics) !== places(diagnostics[k])) throw new Error(`${list[k].source}: check-unified and check-ignores differ: ${JSON.stringify(o.error ?? o.diagnostics)}, ${JSON.stringify(diagnostics[k])}`);
	});
}
/** The warnings of components. @param {Array<{ source: string, options: string }>} list */
async function warnings(list) {
	const inputs = await inputsOf(list);
	const outs = run('check-ignores', inputs);
	agree(inputs, outs.map((/** @type {any} */ o) => o.diagnostics), list);
	// SpansNested, a hypothesis of `check_ignore`
	outs.forEach((/** @type {any} */ o, /** @type {number} */ k) => {
		if (!o.spansNested) throw new Error(`${list[k].source}: the spans of the template are not nested`);
	});
	return outs.map((/** @type {any} */ o, /** @type {number} */ k) => {
		if (o.error) throw new Error(`${list[k].source}: ${o.error}`);
		return warningsOf(o.diagnostics, list[k].source);
	});
}

// split the lines by the answer for each line alone
const alone = split.flatMap((c) => c.lines.map((l) => ({ source: `${c.script}${l}\n`, options: '{ runes: true }' })));
const counts = new Map((await warnings(alone)).map((/** @type {string[]} */ w, /** @type {number} */ i) => [alone[i].source, w.filter(isA11y).length]));
/** @type {Case[]} */
const lines = [];
/** @type {Map<string, number>} */
const total = new Map();
for (const c of split) {
	const n = (/** @type {string} */ l) => counts.get(`${c.script}${l}\n`) ?? 0;
	for (const [suffix, list] of /** @type {const} */ ([['accepted', c.lines.filter((l) => !n(l))], ['reported', c.lines.filter((l) => n(l))]])) {
		if (!list.length) continue;
		const name = `${c.name}-${suffix}`;
		total.set(name, list.reduce((k, l) => k + n(l), 0));
		lines.push({ name, spec: c.spec, description: `${c.description} (the lines that are ${suffix === 'reported' ? '' : 'not '}reported)`, source: `${c.script}${list.join('\n')}\n`.replaceAll('{#snippet s()}', () => `{#snippet s${++snippets}()}`), options: '{ runes: true }' });
	}
}
cases.unshift(...lines);
for (const n of ['ignore-fragments', 'ignore-codes', 'ignore-figure', 'element-attributes']) if (!total.has(`${n}-accepted`) || !total.has(`${n}-reported`)) throw new Error(`${n}: the lines do not differ`);
if (total.has('element-names-reported')) throw new Error('an element is reported for the name that this has');

/** @type {Map<string, string>} */
const files = new Map();
/** @param {string} what */
const head = (what) => [`// Generated by tools/lean-packages/${KEY}.js from the Lean model of ${what}`, `// (Annex D). Do not edit: regenerate.`, "import { defineTest } from '#harness';", ''];
const results = await warnings(cases);
cases.forEach((c, i) => {
	/** @type {string[]} */
	const codes = results[i];
	if (total.has(c.name) && total.get(c.name) !== codes.filter(isA11y).length) throw new Error(`${c.name}: ${codes} warnings, not ${total.get(c.name)}`);
	if (c.some && !codes.length) throw new Error(`${c.name}: no warning`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		[
			...head('the compile warnings'),
			'export default defineTest({',
			`\tspec: ${JSON.stringify(c.spec)},`,
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},`,
			`\tkind: '${c.server ? 'runtime' : codes.length ? 'compile-warning' : 'compile'}',`,
			...(c.server ? ["\tmodes: ['server'],"] : []),
			...(c.options ? [`\tcompileOptions: ${c.options},`] : []),
			`\twarnings: ${JSON.stringify(codes)}`,
			'});',
			''
		].join('\n')
	);
});
{
	// a11y.mode-independent: the same accessibility warnings with all options
	const sets = new Set(cases.flatMap((c, i) => (c.source === MIXED ? [results[i].filter(isA11y).join()] : [])));
	if (sets.size !== 1) throw new Error('the warnings of options-* depend on the options');
	const renderers = cases.flatMap((c, i) => (c.name.startsWith('renderer-') ? [results[i].length > 0] : []));
	if (!renderers.includes(true) || !renderers.includes(false)) throw new Error('the renderer cases do not differ');
}

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, `canon`), without comments. */
const CANON = `/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`): no comments, classes,
 *  styles and attributes in order. */
function canon(nodes) {
	const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
	const value = (el, a) => {
		if (a.name === 'class') return [...new Set(a.value.split(/\\s+/).filter(Boolean))].sort().join(' ');
		if (a.name === 'style') return [...el.style].map((p) => p + ':' + el.style.getPropertyValue(p)).sort().join(';');
		return a.value.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
	};
	let out = '';
	let text = '';
	for (const n of nodes) {
		if (n.nodeType === 3) text += n.data;
		if (n.nodeType !== 1) continue;
		const attrs = [...n.attributes].map((a) => ' ' + a.name + '="' + value(n, a) + '"').sort();
		out += esc(text) + '<' + n.localName + attrs.join('') + '>' + canon(n.childNodes) + '</' + n.localName + '>';
		text = '';
	}
	return out + esc(text);
}`;

// ---- the programs ----------------------------------------------------------------------------------------
const runs = programs.flatMap((p) => VARIANTS.map((variant) => ({ p, variant, options: variant === 'filtered' ? SILENCE : '' })));
const sources = runs.flatMap((r) => Object.keys(r.p.sources).map((name) => ({ r, name, source: programSource(r.p, name, r.variant), options: r.options })));
/** The parameter lists of the snippets without their parentheses, which the tiny oracle of the run
 *  (formal/lean/SvelteRender/Tiny.lean) does not read. @param {any} v */
const bare = (v) => {
	if (v && typeof v === 'object') Object.values(v).forEach(bare);
	if (v?.kind === 'parameters' && typeof v.text === 'string') v.text = v.text.replace(/^\(([^]*)\)$/, '$1');
};
const checks = await inputsOf(sources);
checks.forEach((c) => bare(c.component));
const outs = run(
	'compile-run',
	runs.map((r) => ({
		main: 'main',
		components: sources.flatMap((s, i) => (s.r === r ? [{ name: s.name, props: (r.p.props?.[s.name] ?? []).map((name) => ({ name, default: null })), check: checks[i] }] : [])),
		steps: r.p.state.map((s) => Object.entries(s))
	}))
);
agree(checks, outs.flatMap((/** @type {any} */ o) => o.diagnostics ?? []), sources);
/** @type {Map<string, string>} */
const doms = new Map();
runs.forEach((r, i) => {
	const name = `run-${r.p.name}-${r.variant}`;
	const o = outs[i];
	if (o.error) throw new Error(`${name}: ${JSON.stringify(o.error)}`);
	const codes = warningsOf(o.diagnostics.flat(), name);
	if (!o.accepted) throw new Error(`${name}: rejected`);
	if (codes.some(isA11y) !== (r.variant === 'reported')) throw new Error(`${name}: ${codes}`);
	/** @type {string[]} */
	const dom = o.client;
	if (dom.some((d) => typeof d !== 'string') || dom[0] === dom[1]) throw new Error(`${name}: ${JSON.stringify(dom)}`);
	o.server.forEach((/** @type {any} */ s, /** @type {number} */ k) => {
		if (s.html !== dom[k]) throw new Error(`${name}: server ${JSON.stringify(s)}, client ${dom[k]}`);
	});
	o.hydration.forEach((/** @type {any} */ h, /** @type {number} */ k) => {
		if (h.outcome !== 'hydrated' || h.html !== dom[k]) throw new Error(`${name}: hydration ${JSON.stringify(h)}`);
	});
	const all = JSON.stringify([o.client, o.server, o.hydration]);
	if ((doms.get(r.p.name) ?? all) !== all) throw new Error(`${name}: the behavior depends on the warnings`);
	doms.set(r.p.name, all);
	for (const s of sources) if (s.r === r) files.set(`${name}/${s.name}.svelte`, s.source);
	const what = { reported: 'the warnings are reported', filtered: 'warningFilter rejects the warnings', ignored: 'svelte-ignore comments suppress the warnings' }[r.variant];
	files.set(
		`${name}/test.js`,
		[
			...head('the compiler and of rendering, `compile-run`'),
			CANON,
			'',
			'/** The DOM of the model before and after the update; the same for the three tests of this program. */',
			`const expected = [\n${dom.map((d) => `\t${JSON.stringify(d)}`).join(',\n')}\n];`,
			'',
			'export default defineTest({',
			`\tspec: ${JSON.stringify([ONLY, ...(r.variant === 'filtered' ? [FILTER] : r.variant === 'ignored' ? [IGNORE] : [])])},`,
			`\tdescription: ${JSON.stringify(`${r.p.description}: ${what}, and the component renders, hydrates and updates in the same way (generated from the Lean model)`)},`,
			"\tkind: 'runtime',",
			...(r.options ? [`\tcompileOptions: ${r.options},`] : []),
			`\twarnings: ${JSON.stringify(codes)},`,
			'',
			'\ttest({ target, assert, flushSync, instance }) {',
			"\t\tassert.equal(canon(target.childNodes), expected[0], 'the DOM');",
			'\t\tinstance.next();',
			'\t\tflushSync();',
			"\t\tassert.equal(canon(target.childNodes), expected[1], 'the DOM after the update');",
			'\t},',
			'',
			'\ttestServer({ html, assert }) {',
			"\t\tconst div = document.createElement('div');",
			'\t\tdiv.innerHTML = html;',
			"\t\tassert.equal(canon(div.childNodes), expected[0], 'the server output');",
			'\t}',
			'});',
			''
		].join('\n')
	);
});

// ---- the files --------------------------------------------------------------------------------------------
const tests = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;
if (tests !== cases.length + runs.length) throw new Error('two tests have the same name');
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`90-formal-pkg-${KEY}: ${tests} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`90-formal-pkg-${KEY}: ${tests} tests`);
}
