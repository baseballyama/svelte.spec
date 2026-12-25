#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-04) for the
 * accessibility rules on the content of an element and on the `autocomplete` attribute
 * (sec-a11y-hascontent, sec-a11y-haslabelable, sec-a11y-isvalidautocomplete,
 * sec-a11y-element-specific-checks) from the Lean model (formal/lean/SvelteStatic/A11y.lean,
 * `svelte-model a11y`, the function that the theorems of
 * SvelteStatic/Pkg92AnnexCDiagnostics04.lean are about):
 *
 * - content-*: what counts as content of a `button` (a11y.consider-explicit-label) and of a heading
 *   (a11y.missing-content), the elements that the two rules are for, and what suppresses them;
 * - label-*: which elements are controls, where a control is found (every kind of fragment, the
 *   children of components and of special elements), and the attributes (a11y.label-control);
 * - autocomplete-*: every token of the tables in every place of the grammar, lists that are not in
 *   the grammar, white space and letter case, and the forms of the attributes (a11y.autocomplete);
 * - media-*, figure-*: the first `track` and `figcaption` children and what is around them
 *   (a11y.media-caption, a11y.figcaption-index).
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text;
 * the answers of the oracle `JsText` are computed by tools/lean-check/a11y.js. A test compares the
 * multiset of the codes of the component, which does not say which element is reported. So the
 * elements that the model reports and those that it does not are in different tests, `*-reported`
 * and `*-accepted`. The autofill tokens are read from the clause, not from the tables of the model.
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { a11yInputs, a11yExtras, runA11y } from '../lean-check/a11y.js';
import { BIN } from '../lean-syntax/front.js';

const KEY = '92-annex-c-diagnostics-04';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

// ---- the autofill tokens of the clause (sec-a11y-autofill-tokens) -----------------------------
const clause = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/01-a11y.md'), 'utf8');
/** @param {string} name @param {number} n */
const tokens = (name, n) => {
	const line = clause.split('\n').find((l) => l.startsWith(`- The **${name}** are `));
	const l = [...(line ?? '').matchAll(/`([^`]*)`/g)].map((m) => m[1]);
	if (l.length !== n) throw new Error(`${name}: ${l.length} tokens, not ${n}`);
	return l;
};
const ADDRESS = tokens('address type tokens', 2);
const FIELDS = tokens('autofill field name tokens', 46);
const KINDS = tokens('contact type tokens', 5);
const CONTACT = tokens('contact field name tokens', 10);

// ---- the cases --------------------------------------------------------------------------------
/** @typedef {{ name: string, legacy: boolean, source: string, lines: string[], spec: string[], rules: string[], description: string, count?: number }} Case */
/** @type {Case[]} */
const cases = [];
/** A legacy component has no `$props`, so that `slot`, `svelte:self` and `svelte:component` are not
 * reported as deprecated.
 * @param {string[]} lines @param {boolean} legacy */
const source = (lines, legacy) =>
	(legacy ? '<script>\n\tlet x, tag, Comp;\n</script>\n\n' : "<script>\n\tlet { x, tag, rest, Comp } = $props();\n\tlet v = $state();\n\tfunction f() {}\n</script>\n\n") + lines.join('\n') + '\n';
/** A case, whose elements are split by the answer of the model for the rules `rules`.
 * @param {string} name @param {string[]} spec @param {string} description @param {string[]} lines @param {{ legacy?: boolean, rules?: string[], count?: number }} [o] */
const add = (name, spec, description, lines, { legacy = false, rules = spec, count } = {}) => cases.push({ name, spec, rules, description, lines: [...new Set(lines)], legacy, source: source([...new Set(lines)], legacy), count });

// a11y.consider-explicit-label, a11y.missing-content
const LABEL = 'a11y.consider-explicit-label';
const HEADING = 'a11y.missing-content';
/** Children, some of which count as content. */
const CHILDREN = [
	// text, white space of String.prototype.trim, and U+200B, which is not
	'', ' ', '\n\t', '&nbsp;', '&#xFEFF;&#x3000;', '&#x200B;', 'x', ' . ',
	// nodes that render nothing
	'<!-- c -->', '{x}', "{''}", '{#if x}{/if}', '{#each x as y}{/each}', '{#await x}{/await}', '{#key x}{/key}', '{#snippet s()}{/snippet}', '{@render x()}', '{@html x}', '{@debug x}', '{const c = 1}', '<Comp></Comp>', '<svelte:boundary></svelte:boundary>',
	// elements
	'<b></b>', '<b> &nbsp;</b>', '<b>x</b>', '<b><i></i></b>', '<b><i>x</i></b>', '<b>{x}</b>', '<b></b> <i></i>', '<b></b><i>x</i>', '<template></template>', '<template>x</template>', '<style></style>', '<style>b {}</style>', '<script></script>', '<script>x</script>', '<textarea></textarea>', '<textarea>{x}</textarea>', '<b title="t" aria-label="l"></b>', '<b {...rest}></b>', '<br>', '<my-element></my-element>', '<svg><path d="M0 0"></path></svg>', '<svg><text>x</text></svg>', '<title></title>',
	'<svelte:element this={tag}></svelte:element>', '<svelte:element this={tag}>x</svelte:element>', "<svelte:element this={'img'} alt=\"a\"></svelte:element>", "<svelte:element this={'selectedcontent'}></svelte:element>",
	// popover, img and selectedcontent
	'<b popover>x</b>', '<b popover="auto">x</b>', '<b popover={x}>x</b>', '<b POPOVER>x</b>', '<svelte:element this={tag} popover>x</svelte:element>', '<b popover>x</b>y', '<b><i popover>x</i></b>',
	'<img alt="a">', '<img alt="">', '<img alt>', '<img alt={x}>', '<img ALT="a">', '<img {...rest}>', '<img alt="a" popover>', '<b alt="a"></b>', '<b><img alt="a"></b>',
	'<selectedcontent></selectedcontent>', '<selectedcontent popover></selectedcontent>', '<b><selectedcontent></selectedcontent></b>'
];
add('content-children', [LABEL, HEADING], 'the children of a button and of a heading', CHILDREN.flatMap((c) => [`<button>${c}</button>`, `<h2>${c}</h2>`]));
add(
	'content-legacy',
	[LABEL, HEADING],
	'a legacy slot element, svelte:self and svelte:component count as content, and a slot element inside a template with shadowrootmode is an element like any other',
	['button', 'h2'].flatMap((t) => [`<${t}><slot></slot></${t}>`, `{#if x}<${t}><svelte:self></svelte:self></${t}>{/if}`, `<${t}><svelte:component this={Comp}></svelte:component></${t}>`, `<template shadowrootmode="open"><${t}><slot></slot></${t}></template>`, `<template shadowrootmode="open"><${t}><slot>x</slot></${t}></template>`]),
	{ legacy: true }
);
add(
	'content-elements',
	[LABEL, HEADING],
	'the elements that the two rules are for, without content',
	['a href="/"', 'button', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'h7', 'header', 'hgroup', 'p', 'summary', 'div role="button"', 'div role="heading" aria-level="1"', 'label for="i"', "svelte:element this={'button'}", "svelte:element this={'h1'}", 'my-button'].map((t) => `<${t}></${t.split(' ')[0]}>`).concat(['<input type="button">', '<svg><a href="/"></a></svg>'])
);
add(
	'content-attributes',
	[LABEL, HEADING],
	'the attributes, a spread and the bindings of an element without content',
	['aria-label="l"', 'aria-label=""', 'aria-label={x}', 'aria-labelledby="i"', 'aria-labelledby={x}', 'title="t"', 'title', 'ARIA-LABEL="l"', 'Title="t"', 'aria-description="l"', 'alt="a"', '{...rest}', 'aria-hidden="true"', 'aria-hidden="TRUE"', 'aria-hidden="false"', 'aria-hidden', 'aria-hidden={x}', 'aria-hidden={true}', 'hidden', 'inert', 'inert=""', 'inert="false"', 'inert={x}', 'inert={true}', 'inert="{x}"', 'INERT', 'contenteditable', 'contenteditable bind:textContent={v}', 'contenteditable bind:innerHTML={v}', 'contenteditable bind:innerText={v}', 'bind:clientWidth={v}', 'class:title={x}', 'use:f', '{@attach f}']
		.flatMap((a) => [`<button ${a}></button>`, `<h3 ${a}></h3>`])
);

// a11y.label-control
const CONTROL = 'a11y.label-control';
/** @param {string} c */
const label = (c) => `<label>${c}</label>`;
add(
	'label-elements',
	[CONTROL],
	'the elements inside a label',
	['button title="t"', 'meter', 'output', 'progress', 'select', 'textarea', 'fieldset', 'form', 'optgroup', 'option', 'datalist', 'details', 'object title="t"', 'canvas', 'audio', 'a href="/" title="t"', 'span', 'span tabindex="0" role="textbox"', 'span contenteditable', 'my-input', 'svelte:element this={tag}', "svelte:element this={'b'}", 'x.Input'].map((t) => label(`<${t}></${t.split(' ')[0]}>`)).concat(['', 'x', '{x}', '{@html x}', '{@render x()}', '{@render x?.()}', '<!-- <input> -->', '<input>', '<keygen>', '<input type="hidden">', '<Comp></Comp>', '<svelte:boundary></svelte:boundary>', '<img alt="a">', '{@debug x}', '{const c = 1}', '<script><input></script>', '<style>input {}</style>', '<template><input></template>', '<Input></Input>', '<INPUT></INPUT>'].map(label))
);
/** The places of a descendant. */
const PLACES = ['<b><i>@</i></b>', 'x <b></b>@', '{#if x}@{/if}', '{#if x}x{:else if tag}@{/if}', '{#if x}x{:else}@{/if}', '{#each x as y}@{/each}', '{#each x as y}x{:else}@{/each}', '{#await x}@{/await}', '{#await x}x{:then}@{/await}', '{#await x then y}@{/await}', '{#await x}x{:catch}@{/await}', '{#key x}@{/key}', '{#snippet s()}@{/snippet}', '<svelte:boundary>@</svelte:boundary>', '<svelte:boundary>{#snippet failed()}@{/snippet}</svelte:boundary>', '<b><i>{#if x}{#key x}@{/key}{/if}</i></b>'];
add('label-places', [CONTROL], 'a control, a render tag and other content in every kind of fragment inside a label', PLACES.flatMap((p) => ['<input>', '{@render x()}', '<b>x</b>'].map((c) => label(p.replace('@', c)))));
add(
	'label-legacy',
	[CONTROL],
	'svelte:self, svelte:component and svelte:fragment are no controls, but the elements inside them are found; a component and both kinds of slot elements are controls',
	['', 'x', '<b>x</b>', '<input>', '<b><select></select></b>', '<Comp></Comp>'].flatMap((c) => [
		`{#if x}${label(`<svelte:self>${c}</svelte:self>`)}{/if}`,
		label(`<svelte:component this={Comp}>${c}</svelte:component>`),
		label(`<svelte:component this={Comp}><svelte:fragment slot="s">${c}</svelte:fragment></svelte:component>`),
		label(`<Comp><svelte:fragment slot="s">${c}</svelte:fragment></Comp>`)
	]).concat([label('<slot></slot>'), label('<b><slot name="s">x</slot></b>'), `<template shadowrootmode="open">${label('<slot></slot>')}</template>`, `<template shadowrootmode="open">${label('<b></b>')}</template>`]),
	{ legacy: true }
);
add('label-attributes', [CONTROL], 'the attributes of a label without a control, and other elements', ['', 'for="i"', 'for=""', 'for', 'for={x}', 'FOR="i"', 'data-for="i"', '{...rest}', 'aria-label="l"', 'aria-hidden="true"', 'id="i"', '{@attach f}'].map((a) => `<label ${a}>x</label>`.replace(' >', '>')).concat(['<legend>x</legend>', "<svelte:element this={'label'}>x</svelte:element>", '<my-label>x</my-label>']));

// a11y.autocomplete
const AUTOCOMPLETE = 'a11y.autocomplete';
/** @param {string} v */
const input = (v) => `<input type="text" autocomplete="${v}">`;
add(
	'autocomplete-tokens',
	[AUTOCOMPLETE],
	'every token of the tables alone, after a contact type token and after an address type token, and other names',
	[...FIELDS, ...CONTACT, ...ADDRESS, ...KINDS, 'webauthn', 'section-a', 'bogus', 'names', 'nam', 'cc', 'address', 'address-line4', 'address-level5', 'bday-hour', 'phone', 'password', 'tel-suffix', 'email-address', 'true', 'false', 'constructor']
		.flatMap((t) => [t, `home ${t}`, `billing ${t}`])
		.map(input)
);
add(
	'autocomplete-order',
	[AUTOCOMPLETE],
	'the parts of the grammar in their order, left out, repeated and in another order',
	[
		'section-a shipping name webauthn', 'section-a shipping home tel webauthn', 'section-a name', 'section-a tel', 'section- name', 'section name', 'section-section-a name', 'section-name', 'section-shipping billing name', 'shipping name webauthn', 'home tel webauthn', 'name webauthn', 'tel webauthn', 'off webauthn',
		'section-a section-b name', 'shipping section-a name', 'name section-a', 'shipping billing name', 'shipping shipping name', 'billing', 'section-a shipping', 'section-a home', 'home shipping tel', 'home work tel', 'home home tel', 'tel home', 'tel shipping', 'name shipping', 'name name', 'tel email', 'name tel', 'tel name', 'webauthn name', 'name webauthn webauthn', 'webauthn webauthn', 'shipping webauthn', 'home webauthn', 'section-a webauthn', 'name bogus', 'bogus name',
		...KINDS.map((k) => `shipping ${k} email`), ...KINDS.map((k) => `${k} name`), ...KINDS.map((k) => `${k} webauthn`)
	].map(input)
);
add(
	'autocomplete-text',
	[AUTOCOMPLETE],
	'white space and letter case of the value',
	['NAME', 'Shipping Home TEL WebAuthn', 'SECTION-A name', 'nic&#x212A;name', 'wor&#x212A; tel', 'na&#x4D;e', 'n&#xE4;me', ' name ', ' ', '\n\t', '&nbsp;', 'home  tel', 'home\ttel', 'home\n\ttel', 'home&nbsp;tel', 'home&#x3000;tel', '&#xFEFF;name&#x2028;', 'home&#x200B;tel', '&#x200B;', 'home,tel', 'home-tel', 'na me'].map(input)
);
add(
	'autocomplete-attributes',
	[AUTOCOMPLETE],
	'the forms of the two attributes, a spread, and other elements',
	['type="text" autocomplete', 'type="text" autocomplete=""', 'type="text" autocomplete=bogus', "type='text' autocomplete='bogus'", 'type="text" autocomplete={x}', 'type="text" autocomplete="{x}"', 'type="text" autocomplete="bogus {x}"', "type=\"text\" autocomplete={'bogus'}", 'type="text" AUTOCOMPLETE="bogus"', 'type="text"', 'autocomplete="bogus"', 'autocomplete', 'type autocomplete="bogus"', 'type="" autocomplete="bogus"', 'type={x} autocomplete="bogus"', 'type="{x}" autocomplete="bogus"', 'type="hidden" autocomplete="bogus"', 'type="checkbox" autocomplete="bogus"', 'TYPE="text" autocomplete="bogus"', 'type="text" autocomplete="bogus" {...rest}', '{...rest} type="text" autocomplete', '{...rest} type="text" autocomplete="name"', '{...rest} autocomplete="bogus"', 'type="text" autocomplete="bogus" aria-hidden="true"', 'type="text" autocomplete="bogus" disabled'].map((a) => `<input ${a}>`).concat(
		['select', 'textarea', 'form', 'my-input'].map((t) => `<${t} type="text" autocomplete="bogus"></${t}>`),
		["<svelte:element this={'input'} type=\"text\" autocomplete=\"bogus\"></svelte:element>"]
	)
);

// a11y.media-caption
const CAPTION = 'a11y.media-caption';
add(
	'media-tracks',
	[CAPTION],
	'the first track child of a video, later ones, and ones that are no children',
	['', 'x', '<track>', '<track kind="captions">', "<track kind='captions'>", '<track kind=captions>', '<track kind="capti&#111;ns">', '<track kind="Captions">', '<track kind=" captions">', '<track kind="subtitles">', '<track kind="">', '<track kind>', '<track kind={x}>', '<track kind="{x}">', "<track kind={'captions'}>", '<track KIND="captions">', '<track {...rest}>', '<track kind="subtitles" {...rest}>', '<track label="captions">', '<track use:f>', '<track><track kind="captions">', '<track kind="captions"><track>', '<track kind="subtitles"><track {...rest}>', 'x<source src="s"><!-- c --><track kind="captions">', '{#if x}<track kind="captions">{/if}', '{#if x}<track>{/if}<track kind="captions">', '<b><track kind="captions"></b>', "<svelte:element this={'track'} kind=\"captions\"></svelte:element>", '<my-track kind="captions"></my-track>', '<source kind="captions">', '{@render x()}'].map((c) => `<video src="v">${c}</video>`)
);
add(
	'media-attributes',
	[CAPTION],
	'the attributes of a video without a track, and other elements',
	['src="v"', 'src=""', 'src', 'src={x}', '{...rest}', 'src="v" {...rest}', '', 'SRC="v"', 'srcobject={x}', 'src="v" muted', 'src="v" muted={x}', 'src="v" muted="false"', 'src="v" MUTED', 'src="v" bind:muted={v}', 'src="v" aria-hidden="true"', 'src="v" aria-hidden="false"', 'src="v" aria-hidden={x}', 'src="v" aria-hidden', 'src="v" aria-label="l"', 'src="v" autoplay'].map((a) => `<video ${a}></video>`.replace(' >', '>')).concat(['<video><source src="s"></video>', '<audio src="v"></audio>', '<svelte:element this={\'video\'} src="v"></svelte:element>', '<my-video src="v"></my-video>'])
);

// a11y.figcaption-index
const INDEX = 'a11y.figcaption-index';
const CAP = '<figcaption>c</figcaption>';
/** What can be beside a `figcaption`: entries of the children, and nodes that are none. */
const BESIDE = ['', ' ', '\n\t', '&#32;&#9;', '&#13;', '&#10;', '&nbsp;', '&#12;', '&#x200B;', 'x', '<!-- c -->', ' <!-- c --> ', '{x}', '{#if x}{/if}', '{@html x}', '<p>p</p>', '<p>p</p><!-- c -->', '<Comp></Comp>', "<svelte:element this={'figcaption'}>c</svelte:element>", '<b>{#if x}<i>c</i>{/if}</b>'];
add('figure-beside', [INDEX], 'what is before and after the figcaption of a figure', BESIDE.flatMap((b) => [`<figure>${b}${CAP}<p>p</p></figure>`, `<figure><p>p</p>${CAP}${b}</figure>`]));
add(
	'figure-captions',
	[INDEX],
	'several figcaption children, ones that are no children, the attributes of the figure, and other elements',
	['', '<p>p</p>', CAP, `${CAP}${CAP}`, `${CAP}<p>p</p>${CAP}<p>p</p>`, `<p>p</p>${CAP}${CAP}`, `<p>p</p>${CAP}<p>p</p>${CAP}<p>p</p>`, `<p>p</p>{#if x}${CAP}{/if}<p>p</p>`, `<p>p</p><div>${CAP}</div><p>p</p>`, `<p>p</p><Comp>${CAP}</Comp><p>p</p>`, `<p>p</p>{#if x}${CAP}{/if}${CAP}<p>p</p>`].map((c) => `<figure>${c}</figure>`).concat(
		['{...rest}', 'aria-label="l"', 'aria-hidden="true"', 'title="t"'].map((a) => `<figure ${a}><p>p</p>${CAP}<p>p</p></figure>`),
		[`<div><p>p</p>${CAP}<p>p</p></div>`, `<svelte:element this={'figure'}><p>p</p>${CAP}<p>p</p></svelte:element>`, `<figure><p>p</p><figure><p>p</p>${CAP}<p>p</p></figure><p>p</p></figure>`]
	)
);

// ---- the model --------------------------------------------------------------------------------
/** The answers of `a11y` for source texts. @param {string[]} sources @returns {Promise<any[]>} */
const answers = async (sources) => {
	const inputs = await a11yInputs(sources.map((source) => ({ source })));
	inputs.forEach((x, i) => {
		if (!x) throw new Error(`the model rejects the source text ${sources[i]}`);
	});
	const outs = runA11y(BIN, inputs.map((x) => ({ .../** @type {any} */ (x), ...a11yExtras(/** @type {any} */ (x).component) })), ROOT);
	outs.forEach((/** @type {any} */ r, /** @type {number} */ i) => {
		if (r.error) throw new Error(`${r.error}: ${sources[i]}`);
	});
	return outs;
};
/** The number of warnings of some rules. @param {any} r @param {string[]} rules */
const countOf = (r, rules) => r.warnings.filter((/** @type {any} */ w) => rules.includes(w.rule)).length;

// split the cases by the answer for each element alone
const elements = [...new Set(cases.flatMap((c) => c.lines.map((l) => source([l], c.legacy))))];
const alone = new Map((await answers(elements)).map((r, i) => [elements[i], r]));
for (const c of cases.splice(0)) {
	const n = (/** @type {string} */ l) => countOf(alone.get(source([l], c.legacy)), c.rules);
	const reported = c.lines.filter((l) => n(l) > 0);
	const accepted = c.lines.filter((l) => n(l) === 0);
	const total = reported.reduce((k, l) => k + n(l), 0);
	if (!reported.length || !accepted.length) add(c.name, c.spec, c.description, c.lines, { ...c, count: total });
	else {
		add(`${c.name}-accepted`, c.spec, `${c.description}: the elements that are not reported`, accepted, { ...c, count: 0 });
		add(`${c.name}-reported`, c.spec, `${c.description}: the elements that are reported`, reported, { ...c, count: total });
	}
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two tests have the same name');
const outs = await answers(cases.map((c) => c.source));

/** The requirements of the package that are rules: each must be cited by a test with its warning. */
const REQS = [LABEL, HEADING, CONTROL, AUTOCOMPLETE, CAPTION, INDEX];
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Set<string>} */
const emitted = new Set();
let warnTests = 0;
cases.forEach((c, i) => {
	const r = outs[i];
	if (r.mode !== (c.legacy ? 'legacy' : 'runes')) throw new Error(`${c.name}: mode ${r.mode}`);
	if (countOf(r, c.rules) !== c.count) throw new Error(`${c.name}: ${countOf(r, c.rules)} warnings of ${c.rules}, not ${c.count}`);
	/** @type {string[]} */
	const codes = r.warnings.map((/** @type {any} */ w) => w.code).sort();
	/** @type {string[]} */
	const rules = r.warnings.map((/** @type {any} */ w) => w.rule);
	rules.forEach((x) => emitted.add(x));
	if (codes.length) warnTests++;
	const spec = [...new Set([...c.spec, ...rules])].sort();
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		[
			`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the accessibility`,
			`// diagnostics (formal/lean/SvelteStatic/A11y.lean, Annex D, \`a11y\`; mode ${r.mode}). Do not edit: regenerate.`,
			"import { defineTest } from '#harness';",
			'',
			'export default defineTest({',
			`\tspec: ${JSON.stringify(spec)},`,
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},`,
			`\tkind: '${codes.length ? 'compile-warning' : 'compile'}',`,
			`\twarnings: ${JSON.stringify(codes)}`,
			'});',
			''
		].join('\n')
	);
});
for (const r of REQS) if (!emitted.has(r)) throw new Error(`no test has a warning of ${r}`);

// ---- the files --------------------------------------------------------------------------------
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
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests, ${warnTests} compile-warning, ${cases.length - warnTests} compile`);
}
