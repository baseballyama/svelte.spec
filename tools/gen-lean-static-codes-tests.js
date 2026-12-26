#!/usr/bin/env node
// Generates conformance tests from the Lean model of the compile codes that `check` does not
// decide (formal/lean/SvelteStatic/CodesRules.lean and CodesCss.lean, `svelte-model check-codes`;
// spec/93-annex-d-formal/05-static.md, sec-annex-d-static-codes).
//
//   node tools/gen-lean-static-codes-tests.js [--out DIR] [--clean] [--dry]
//
// Each family below enumerates small components (and compile options) for one group of rules:
// the compile options (sec-validatecompileoptions), the customElement attribute of
// `<svelte:options>` (sec-svelte-options-custom-element), the HTML structure rules
// (sec-html-structure: IsValidChild, IsValidDescendant, the text placement and the closing by
// start tags), the targets of bindings (sec-validatebindtarget), the rules of style sheets
// (sec-style-early-errors-list), template tags, markup names, the component structure,
// TypeScript, bidirectional control characters and the words of `svelte-ignore` comments. The
// model decides each component with `checkAll` (abstract syntax of the Lean front end, JavaScript
// facts of convert.js, the oracle JsCodes of tools/lean-check/codes.js). A component for which
// the model reports one error code is a `compile-error` test with that code; a component with
// more than one error code is left out (which error a compiler reports first is not specified);
// otherwise the test is `compile-warning` with the model's warnings, or `compile` with
// `warnings: []`. Each case lists the requirements it exercises (`specFor`, the one that decides a
// case without diagnostics first). A test cites, for each of its codes, the requirements of its case
// that define the code (their text names it, its row of Annex C cites them or their clause, or the
// tests outside 90-formal-* that expect it cite them); a code that no requirement of the case
// defines (a code of another rule that the component also triggers) is cited with the requirement
// that the tests outside 90-formal-* that expect it cite most often. A test without diagnostics cites
// the first requirement of its case. The components avoid the constructs of the codes that the
// model does not decide (accessibility, unused selectors, state_referenced_locally).

import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { a11yInputs } from './lean-check/a11y.js';
import { codesInput, warningCodes } from './lean-check/codes.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const EXE = path.join(LEAN, '.lake/build/bin/svelte-model');
const SUITE = path.join(ROOT, 'tests/suite');
const DIR = '90-formal-static-codes';
const args = process.argv.slice(2);
const opt = (n, d) => (args.includes(`--${n}`) ? args[args.indexOf(`--${n}`) + 1] : d);
const out = path.resolve(opt('out', path.join(SUITE, DIR)));
const clean = args.includes('--clean');
const dry = args.includes('--dry');

// ---- the requirements that each case exercises ---------------------------------------------------
// `spec` lists the requirement ids of the case, the one that decides a case without diagnostics
// first. For each code of a test, the test cites the ids of `spec` that define the code (`pick:
// 'first'`: the first such id; `pick: 'all'`: all of them; `pick: 'own'`: the whole `spec`).
const REMOVED = ['legacy', 'format', 'tag', 'sveltePath', 'errorMode', 'varsReport'];
const REMOVED_WARNING = ['enableSourcemap', 'hydratable', 'loopGuardTimeout', 'ssr'];
const RESERVED = ['font-face', 'annotation-xml', 'color-profile', 'missing-glyph', 'font-face-src'];
const KNOWN_OPTIONS = ['dev', 'namespace', 'css', 'fragments', 'experimental', 'compatibility', 'runes', 'customElement', 'preserveComments', 'preserveWhitespace', 'discloseVersion', 'hmr', 'name', 'cssHash', 'cssOutputFilename', 'outputFilename', 'modernAst', 'rootDir', 'warningFilter', 'accessors', 'immutable'];
const BIND_VALID = { value: ['input', 'textarea', 'select'], checked: ['input'], group: ['input'], files: ['input'], indeterminate: ['input'], open: ['details'], currentTime: ['audio', 'video'], duration: ['audio', 'video'], paused: ['audio', 'video'], playbackRate: ['audio', 'video'], naturalWidth: ['img'], scrollY: ['svelte:window'], innerWidth: ['svelte:window'], online: ['svelte:window'], activeElement: ['svelte:document'], fullscreenElement: ['svelte:document'] };
const BIND_ANY_BUT = { innerHTML: ['svelte:window', 'svelte:document'], innerText: ['svelte:window', 'svelte:document'], textContent: ['svelte:window', 'svelte:document'], clientWidth: ['svelte:window', 'svelte:document'], contentRect: ['svelte:window', 'svelte:document'], focused: [], this: [] };
const CSS_IDS = ['css.global-block.combinator', 'css.global-block.declaration', 'css.global-block.list', 'css.global-block.list-mixed', 'css.global-block.modifier', 'css.global-block.modifier-start', 'css.global-block.nested-modifier-start', 'css.global-block.placement', 'css.global.placement', 'css.global.selector', 'css.global.selector-list', 'css.global.type-after', 'css.nesting.placement', 'css.selector.leading-combinator'];
const MARKUP_IDS = ['attr.name.invalid', 'attr.warning.illegal-colon', 'attr.warning.property-name', 'attr.warning.quoted', 'markup.warning.self-closing', 'markup.classify.special'];
const uniq = (l) => [...new Set(l)];
/** The markup of a case after its script. */
const markupOf = (src) => src.replace(/<script[\s\S]*?<\/script>\s*/g, '').trim();
function specFor(family, c) {
	const src = c.source;
	const m = markupOf(src);
	switch (family) {
		case 'options': {
			const of = (k) => (REMOVED.includes(k) ? 'options.compile.removed' : REMOVED_WARNING.includes(k) ? 'options.compile.removed-warning' : k === 'accessors' || k === 'immutable' ? 'options.compile.deprecated-warning' : k === 'css' ? 'options.compile.css-value' : KNOWN_OPTIONS.includes(k) ? 'options.compile.invalid-value' : 'options.compile.unrecognised');
			return { spec: uniq([...Object.keys(c.co ?? {}).map(of), 'options.compile.invalid-value', 'options.compile.unrecognised']) };
		}
		case 'ce-tag': {
			const t = /customElement="([^"]*)"/.exec(src)?.[1] ?? '';
			return { spec: t === '' ? ['options.ce.empty-tag'] : RESERVED.includes(t) ? ['options.ce.reserved', 'options.ce.tagname'] : ['options.ce.tagname', 'options.ce.reserved'] };
		}
		case 'ce-value': {
			const v = /customElement=(.*) \/>/.exec(src)[1];
			const first = v === '{null}' ? 'options.ce.null' : v.includes('...') ? 'options.ce.object-shape' : /props: \{ a: \{ type|props: \{ a: \{ reflect|props: \{\}/.test(v) && !v.includes('tag:') ? 'options.ce.valid-object' : v.includes('props') && !v.includes('tag:') ? 'options.ce.props' : v.includes('shadow') && !v.includes('tag:') ? 'options.ce.shadow' : v.includes('extend') && !v.includes('tag:') ? 'options.ce.valid-object' : v.includes('tag:') ? 'options.ce.tagname' : v.startsWith('{{') ? 'options.ce.valid-object' : 'options.ce.non-object';
			return { spec: uniq([first, 'options.ce.non-object', 'options.ce.object-shape', 'options.ce.tagname', 'options.ce.props', 'options.ce.shadow', 'options.ce.valid-object']) };
		}
		case 'ce-option':
			return { spec: ['options.element.missing-custom-element'] };
		case 'ce-props':
			return { spec: ['props.warn.custom-element'] };
		case 'structure': {
			const first = /<div><style>/.test(src) ? 'source.structure.nested-style' : /<style>[\s\S]*<style>/.test(src) ? 'source.style.duplicate' : /<script[\s\S]*<script/.test(src) ? 'source.script.duplicate' : /context="module"/.test(src) ? 'source.script.context-deprecated' : /context/.test(src) ? 'source.script.context-value' : /module=/.test(src) ? 'source.script.module-value' : /<script (server|default)/.test(src) ? 'source.script.reserved-attribute' : /<script test=/.test(src) ? 'source.script.unknown-attribute' : /generics/.test(src) ? 'source.script.generics' : /lang="ts"/.test(src) ? 'ts.lang' : 'source.script.static-attributes';
			return { spec: uniq([first, 'source.script.duplicate', 'source.style.duplicate', 'source.script.context-value', 'source.script.context-deprecated', 'source.script.module-value', 'source.script.reserved-attribute', 'source.script.unknown-attribute']) };
		}
		case 'placement': {
			const p = /^<([a-z0-9-]+)/.exec(m)[1];
			const first = p === 'template' ? 'html.placement.template' : /-/.test(m.replace(/<\/?[a-z]+[ >]/g, '')) || p.includes('-') || m.includes('<my-el') ? 'html.placement.custom-elements' : 'html.placement.parent';
			return { spec: uniq([first, 'html.placement.parent', 'html.text-placement']) };
		}
		case 'placement-tree': {
			const first = /^<(table|tr|tbody|thead|colgroup|html|select|ul)>[^<]|<\/td>y/.test(m) ? 'html.text-placement' : /\{#|\{@render/.test(m) ? 'html.placement.block-warning' : /shadowrootmode/.test(m) ? 'html.placement.template' : /svelte:element|<Comp/.test(m) ? 'html.placement.boundary' : /<svg>|<math>/.test(m) ? 'html.placement.parent' : 'html.placement.ancestor';
			return { spec: uniq([first, 'html.placement.ancestor', 'html.placement.parent', 'html.text-placement']) };
		}
		case 'autoclose':
			return /<div><[a-z]+>a<[a-z]+>/.test(m) && m.startsWith('<div>') && !m.startsWith('<div><p>a<div>') ? { spec: ['html.autoclose.start-tag', 'html.autoclose.warning-start'], pick: 'all' } : { spec: ['html.autoclose.start-tag', 'html.autoclose.end-tag', 'html.autoclose.warning-start', 'html.autoclose.warning-end', ...(m.includes('{#if') ? ['html.placement.block-warning'] : [])], pick: 'all' };
		case 'bind': {
			if (m.includes('<Comp')) return { spec: ['bind.target.component'] };
			if (m.startsWith('{#each')) return { spec: ['each.bind-rest'] };
			const [, e, n] = /^<([^ >]+(?: [^ >]*?)??)(?: alt="a")? bind:([A-Za-z]+)/.exec(m) ?? [];
			const full = /^<(.*?) bind:/.exec(m)[1].replace(' alt="a"', '');
			const name = full.split(' ')[0];
			const first =
				!(n in BIND_VALID) && !(n in BIND_ANY_BUT) ? 'bind.target.unknown-name'
				: BIND_VALID[n] && !BIND_VALID[n].includes(name) ? 'bind.target.valid-elements'
				: BIND_ANY_BUT[n]?.includes(name) ? 'bind.target.invalid-elements'
				: n === 'checked' && name === 'input' ? 'bind.target.checked-type'
				: n === 'files' && name === 'input' ? 'bind.target.files-type'
				: name === 'input' && full.includes('{x}') ? 'bind.target.input-type'
				: name === 'select' && full.includes('multiple') && n === 'value' ? 'bind.target.select-multiple'
				: ['innerHTML', 'innerText', 'textContent'].includes(n) ? 'bind.target.contenteditable'
				: BIND_VALID[n] ? 'bind.target.valid-elements'
				: 'bind.target.general';
			void e;
			return { spec: uniq([first, 'bind.target.valid-elements', 'bind.target.invalid-elements', 'bind.target.unknown-name', 'bind.target.checked-type', 'bind.target.files-type', 'bind.target.input-type', 'bind.target.select-multiple', 'bind.target.contenteditable', 'bind.target.svg-offset-width']) };
		}
		case 'css': {
			const r = /<style>\n\t([\s\S]*)\n<\/style>/.exec(src)[1];
			const first = /^[>+~]|\{ [>+~]/.test(r) ? 'css.selector.leading-combinator' : r.includes('&') ? 'css.nesting.placement' : /:global[ .{>]|:global$/.test(r) ? 'css.global.block' : r.includes(':global(') ? 'css.global.fn' : 'css.global.selector';
			return { spec: [first, ...CSS_IDS], pick: 'all' };
		}
		case 'tag':
			return { spec: m.includes('{@render') && !m.includes('{#snippet t') ? ['render.invalid-expression', 'render.call-apply-bind', 'render.spread-argument'] : m.includes('{@debug') ? ['debug.invalid-arguments', 'debug.syntax'] : /\{@const [a-z] = [a-z]/.test(m) || /export let/.test(src) ? ['const.cycle'] : m.includes('{@const') ? ['const.sequence', 'const.syntax'] : ['snippet.rest-parameter'] };
		case 'markup': {
			if (/import comp|function comp/.test(src)) return { spec: ['markup.warning.component-name-lowercase'] };
			const first = /^<svelte:(foo|Window)/.test(m) ? 'markup.classify.special' : / \/>/.test(m) ? 'markup.warning.self-closing' : /title="/.test(m) ? 'attr.warning.quoted' : /className|htmlFor|classname/.test(m) ? 'attr.warning.property-name' : /[a-z]:[a-z]/.test(m.replace(/svelte:[a-z]+/g, '')) ? 'attr.warning.illegal-colon' : m.startsWith('<svelte:') ? 'markup.classify.special' : 'attr.name.invalid';
			return { spec: uniq([first, ...MARKUP_IDS]) };
		}
		case 'ts': {
			const s = markupOf(src) + ' ' + (/<script lang="ts">\n\tfunction d\(\.\.\._: any\[\]\) \{\}\n\t(.*)\n/.exec(src)?.[1] ?? '');
			return { spec: /enum/.test(s) ? ['ts.invalid.enum'] : /private|readonly/.test(s) ? ['ts.invalid.parameter-property'] : /accessor/.test(s) ? ['ts.invalid.accessor'] : /@d /.test(s) ? ['ts.invalid.decorator'] : /namespace|module|global/.test(s) ? ['ts.invalid.namespace'] : /\b(type|interface|abstract) /.test(s) ? ['ts.erase.declarations'] : / as |<number>/.test(s) ? ['ts.erase.expressions'] : ['ts.erase.annotations'], pick: 'own' };
		}
		case 'bidi':
			return { spec: m.startsWith('<!--') ? (m.includes('<p>') ? ['text.warning.bidi', 'markup.ignore.suppress'] : ['text.warning.bidi-ignore']) : /\{['`]/.test(m) ? ['text.warning.bidi-js'] : /<script>\n\t\/\/ svelte-ignore/.test(src) ? ['text.warning.bidi-js', 'markup.ignore.script'] : /<script>\n\tconst a = '/.test(src) ? ['text.warning.bidi-js'] : ['text.warning.bidi'], pick: 'own' };
		case 'ignore': {
			if (src.includes('<style>')) return { spec: ['markup.ignore.unknown-code'], pick: 'own' };
			if (src.includes('// svelte-ignore foo')) return { spec: ['markup.ignore.script', 'markup.ignore.unknown-code'], pick: 'own' };
			const w = /svelte-ignore ([^>]*?) -->/.exec(src)[1];
			const runes = src.includes('$props()');
			if (!runes) return { spec: ['markup.ignore.legacy-list'], pick: 'own' };
			if (/^foo[ ,]/.test(w)) return { spec: ['markup.ignore.runes-list', 'markup.ignore.unknown-code'], pick: 'own' };
			return /-/.test(w) ? { spec: ['markup.ignore.legacy-code', 'markup.ignore.unknown-code', 'markup.ignore.legacy-table'], pick: 'all' } : { spec: ['markup.ignore.unknown-code', 'markup.ignore.legacy-code'] };
		}
		case 'rune':
			return { spec: src.includes('<script module>') ? ['state.rune.invalid-usage'] : ['state.rune.invalid-usage-instance', 'state.rune.invalid-usage'] };
		case 'renderer':
			return { spec: src.includes('{@html') ? ['html-tag.custom-renderer'] : c.co?.experimental?.customRenderer ? ['renderer.select.attribute', 'options.element.custom-renderer-disabled'] : ['options.element.custom-renderer-disabled'] };
		default:
			return {};
	}
}

/** @type {Array<{ name: string, source: string, co?: any, spec: string[], pick?: string, level?: string, description: string }>} */
const cases = [];
const counters = {};
const add = (family, c) => {
	const i = (counters[family] = (counters[family] ?? 0) + 1) - 1;
	cases.push({ ...c, ...(c.fixed ? {} : specFor(family, c)), name: `${family}-${String(i).padStart(3, '0')}` });
};
const RUNES = "<script>\n\tlet { x } = $props();\n\tlet v = $state();\n</script>\n\n";

// ---- compile options (sec-validatecompileoptions) ----------------------------------------------
{
	const options = [
		{}, { dev: true }, { dev: 'yes' }, { dev: 1 }, { foo: 1 }, { Dev: true }, { toString: 1 }, { hasOwnProperty: true },
		{ legacy: {} }, { format: 'esm' }, { tag: 'my-el' }, { sveltePath: 'svelte' }, { errorMode: 'warn' }, { varsReport: 'full' },
		{ loopGuardTimeout: 10 }, { enableSourcemap: true }, { hydratable: true }, { hydratable: false, enableSourcemap: false },
		{ legacy: {}, foo: 1 }, { dev: 'x', format: 'esm' }, { dev: 'x', foo: 1 },
		{ accessors: true }, { immutable: true }, { accessors: false, immutable: false },
		{ namespace: 'svg' }, { namespace: 'mathml' }, { namespace: 'foreign' }, { namespace: 'SVG' },
		{ css: 'injected' }, { css: 'external' }, { css: 'none' },
		{ fragments: 'tree' }, { fragments: 'html' }, { fragments: 'dom' },
		{ experimental: {} }, { experimental: { async: true } }, { experimental: { async: 'yes' } }, { experimental: { foo: true } }, { experimental: 1 }, { experimental: null }, { experimental: [] },
		{ compatibility: {} }, { compatibility: { componentApi: 4 } }, { compatibility: { componentApi: 5 } }, { compatibility: { componentApi: 3 } }, { compatibility: { componentApi: '4' } }, { compatibility: { foo: 1 } }, { compatibility: 4 },
		{ runes: true }, { runes: false },
		{ customElement: false }, { customElement: 'yes' }, { preserveComments: true }, { preserveComments: 'x' }, { preserveWhitespace: 1 },
		{ discloseVersion: false }, { discloseVersion: 'no' }, { hmr: false }, { hmr: 0 }, { name: 'App' }, { name: 1 },
		{ cssHash: 'x' }, { cssOutputFilename: 'a.css' }, { cssOutputFilename: 1 }, { outputFilename: 'a.js' }, { modernAst: true }, { modernAst: 'x' },
		{ rootDir: '/' }, { rootDir: 1 }, { warningFilter: 1 }
	];
	for (const co of options) add('options', { source: '<p>x</p>\n', co, spec: ['options.compile.invalid-value'], description: `the compile options ${JSON.stringify(co)}` });
}

// ---- the customElement attribute of <svelte:options> (sec-svelte-options-custom-element) ----------
{
	const tags = ['my-el', 'my-element', 'x-1', 'a-b-c', 'a-', 'my-é', 'my-😀', 'My-el', 'my-El', 'x', 'myel', '-a', '1-a', 'a.b-c', 'a_b-c', 'font-face', 'annotation-xml', 'color-profile', 'missing-glyph', 'font-face-src', 'a b-c', ''];
	for (const t of tags) add('ce-tag', { source: `<svelte:options customElement=${JSON.stringify(t)} />\n\n<p>x</p>\n`, co: { customElement: true }, spec: ['options.custom-element.tag-name'], description: `the custom element tag name ${JSON.stringify(t)}` });
	const values = [
		'{null}', '{{}}', '{{ tag: "my-el" }}', '{{ tag: "My-el" }}', '{{ tag: null }}', '{{ tag: 1 }}', '{{ tag: x }}',
		'{{ shadow: "none" }}', '{{ shadow: "open" }}', '{{ shadow: "closed" }}', '{{ shadow: {} }}', '{{ shadow: { mode: "open" } }}', '{{ shadow: x }}',
		'{{ props: {} }}', '{{ props: { a: { type: "String" } } }}', '{{ props: { a: { reflect: true, attribute: "a-b" } } }}', '{{ props: 1 }}', '{{ props: x }}', '{{ props: { a: 1 } }}',
		'{{ extend: (c) => c }}', '{{ extend: x }}', '{{ extend: 1 }}', '{x}', '{1}', '{"my-el"}', '"{x}"', '{[]}', '{{ ...x }}', '{{ tag: "my-el", props: {}, shadow: "none", extend: (c) => c }}'
	];
	for (const v of values) add('ce-value', { source: `<script>\n\tconst x = {};\n</script>\n\n<svelte:options customElement=${v} />\n\n<p>x</p>\n`, co: { customElement: true }, spec: ['options.custom-element.tag-name'], description: `the customElement attribute ${v}` });
	for (const co of [{}, { customElement: true }, { customElement: false }]) {
		add('ce-option', { source: '<svelte:options customElement="my-el" />\n\n<p>x</p>\n', co, spec: ['options.custom-element.tag-name'], description: `a custom element tag name with the compile options ${JSON.stringify(co)}` });
		add('ce-option', { source: '<p>x</p>\n', co, spec: ['options.custom-element.tag-name'], description: `no customElement attribute with the compile options ${JSON.stringify(co)}` });
	}
	const props = [
		['let props = $props();', ''], ['let { a, ...rest } = $props();', ''], ['let { a } = $props();', ''],
		['let props = $props();', '<svelte:options customElement={{ props: { a: {} } }} />'], ['let { a, ...rest } = $props();', '<svelte:options customElement={{ props: {} }} />']
	];
	for (const [s, o] of props) add('ce-props', { source: `${o}${o ? '\n\n' : ''}<script>\n\t${s}\n</script>\n\n<p>x</p>\n`, co: { customElement: true }, spec: ['options.custom-element.tag-name'], description: `the props of a custom element: ${s} ${o}`.trim() });
}

// ---- component structure (sec-component-structure-early-errors) --------------------------------
{
	const sources = [
		'<script>\n</script>\n<script>\n</script>\n',
		'<script module>\n</script>\n<script module>\n</script>\n',
		'<script module>\n</script>\n<script>\n</script>\n',
		'<script context="module">\n</script>\n',
		'<script context="x">\n</script>\n',
		'<script context="instance">\n</script>\n',
		'<script context={x}>\n</script>\n',
		'<script module="x">\n</script>\n',
		'<script module={true}>\n</script>\n',
		'<script context>\n</script>\n',
		'<script type="module">\n</script>\n',
		'<script server>\n</script>\n',
		'<script default>\n</script>\n',
		'<script test="x">\n</script>\n',
		'<script lang="ts">\n</script>\n',
		'<script generics="T">\n</script>\n',
		'<style>\n</style>\n<style>\n</style>\n',
		'<style>\n</style>\n<div><style>\n</style></div>\n'
	];
	for (const s of sources) add('structure', { source: s, spec: ['source.structure.script-count'], description: 'the scripts and styles of a component' });
}

// ---- HTML structure (sec-html-structure) ----------------------------------------------------------
{
	const CLOSERS = { li: ['li'], dt: ['dt', 'dd'], dd: ['dt', 'dd'], p: ['address', 'article', 'aside', 'blockquote', 'div', 'dl', 'fieldset', 'footer', 'form', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'header', 'hgroup', 'hr', 'main', 'menu', 'nav', 'ol', 'p', 'pre', 'section', 'table', 'ul'], rt: ['rt', 'rp'], rp: ['rt', 'rp'], optgroup: ['optgroup'], option: ['option', 'optgroup'], thead: ['tbody', 'tfoot'], tbody: ['tbody', 'tfoot'], tfoot: ['tbody'], tr: ['tr', 'tbody'], td: ['td', 'th', 'tr'], th: ['td', 'th', 'tr'] };
	const VOID = new Set(['col', 'hr', 'br', 'input', 'frame']);
	const NO_TEXT = new Set(['html', 'table', 'tbody', 'tfoot', 'thead', 'tr', 'colgroup', 'head', 'frameset', 'select', 'ul', 'ol', 'dl', 'optgroup']);
	const tag = (t, content) => (VOID.has(t) ? `<${t}>` : `<${t}${t === 'a' ? ' href="/"' : ''}>${content}</${t}>`);
	// attributes and content that keep the accessibility rules quiet (a11y_missing_attribute,
	// a11y_missing_content, a11y_consider_explicit_label)
	const attrs = (p) => (p === 'a' ? ' href="/"' : p === 'html' ? ' lang="en"' : '');
	const LABELLED = new Set(['a', 'button', 'h1', 'h3']);
	const inner = (c) => (NO_TEXT.has(c) ? '' : 'x');
	const parents = ['p', 'li', 'dt', 'dd', 'ul', 'dl', 'table', 'thead', 'tbody', 'tr', 'td', 'th', 'colgroup', 'select', 'option', 'optgroup', 'a', 'button', 'form', 'h1', 'h3', 'rt', 'div', 'span', 'my-el', 'template', 'html', 'head', 'frameset'];
	const children = ['div', 'p', 'li', 'dt', 'dd', 'tr', 'td', 'th', 'tbody', 'thead', 'tfoot', 'caption', 'colgroup', 'col', 'option', 'optgroup', 'a', 'button', 'form', 'h2', 'span', 'hr', 'body', 'head', 'frame', 'rp', 'style', 'template', 'my-el'];
	for (const p of parents) {
		const lines = [];
		for (const c of children) {
			// a start tag that closes the parent is a separate test (element_implicitly_closed)
			if ((CLOSERS[p] ?? []).includes(c)) continue;
			if (c === 'style' || c === 'head' || c === 'body') continue;
			lines.push(`<${p}${attrs(p)}>${tag(c, inner(c))}${LABELLED.has(p) && (NO_TEXT.has(c) || VOID.has(c)) ? 'x' : ''}</${p}>`);
		}
		// one test per child, so that each test has at most one error
		lines.forEach((l, i) => add('placement', { source: l + '\n', spec: ['html.placement.parent'], description: `an element directly inside ${p} (${i})` }));
	}
	// blocks between the element and its parent downgrade to warnings; text placement; descendants
	const blocked = [
		'<p>{#if true}<div>x</div>{/if}</p>',
		'<table>{#each [1] as i}<tr><td>x</td></tr>{/each}</table>',
		'<ul>{#key 1}<div>x</div>{/key}</ul>',
		'<tr>{#await 1}<td>x</td>{:then}<div>y</div>{/await}</tr>',
		'<p>{#snippet s()}<div>x</div>{/snippet}{@render s()}</p>',
		'<a href="/"><span><a href="/">x</a></span></a>',
		'<a href="/">{#if true}<span><a href="/">x</a></span>{/if}</a>',
		'<form><div><form>x</form></div></form>',
		'<button><span><button>x</button></span></button>',
		'<h1><span><h2>x</h2></span></h1>',
		'<p><span><div>x</div></span></p>',
		'<dt><span><dd>x</dd></span></dt>',
		'<dl><dt><span><dd>x</dd></span></dt></dl>',
		'<dl><div><dt><span><dd>x</dd></span></dt></div></dl>',
		'<dt><my-el><dd>x</dd></my-el></dt>',
		'<option><span><option>x</option></span></option>',
		'<table>x</table>', '<tr>x</tr>', '<tbody>x</tbody>', '<thead> </thead>', '<colgroup>x</colgroup>', '<html>x</html>', '<select>x</select>', '<ul>x</ul>',
		'<table>{x}</table>', '<table>{#if true}x{/if}</table>', '<table>&nbsp;</table>', '<tr><td>x</td>y</tr>',
		'<template shadowrootmode="open"><slot><div>x</div></slot></template>',
		'<p><svelte:element this="div">x</svelte:element></p>',
		'<p><Comp><div>x</div></Comp></p>',
		'<svg><p>x</p></svg>',
		'<math><div>x</div></math>'
	];
	for (const b of blocked) {
		const src = (b.includes('{x}') ? RUNES : '') + (b.includes('<Comp') ? "<script>\n\timport Comp from './Comp.svelte';\n</script>\n\n" : '') + b + '\n';
		add('placement-tree', { source: src, spec: ['html.placement.parent'], description: 'placement of elements and text across blocks and ancestors' });
	}
	// start tags that close the open element (sec-closed-by-start-tag)
	for (const [p, cs] of Object.entries(CLOSERS)) {
		for (const c of cs) {
			if (VOID.has(c)) continue;
			add('autoclose', { source: `<div><${p}>a<${c}>${inner(c)}</${c}></div>\n`, spec: ['html.closing.start-tag'], description: `the start tag ${c} closes an open ${p}` });
		}
	}
	for (const s of ['<ul><li>a<li>b</ul>', '<div><p>a<div>b</div></div>', '<p>a<my-el>b</my-el></p>', '<p>a<span>b</span></p>', '<select><option>a<option>b</select>', '<table><tr><td>a<td>b</tr></table>', '<ul><li>a{#if true}<li>b</li>{/if}</ul>', '<dl><dt>a<dd>b</dl>'])
		add('autoclose', { source: s + '\n', spec: ['html.closing.start-tag'], description: 'elements closed by start tags and by end tags of their ancestors' });
}

// ---- bindings (sec-validatebindtarget) --------------------------------------------------------------
{
	const elements = ['div', 'div contenteditable', 'div contenteditable="true"', 'div contenteditable={x}', 'input', 'input type="checkbox"', 'input type="radio"', 'input type="file"', 'input type="number"', 'input type={x}', 'input type="{x}"', 'select', 'select multiple', 'select multiple={x}', 'textarea', 'video', 'audio', 'img', 'details', 'dialog', 'canvas', 'svelte:window', 'svelte:document', 'svelte:body', 'svelte:element this="div"', 'my-el', 'svg'];
	const names = ['value', 'checked', 'group', 'files', 'indeterminate', 'this', 'innerHTML', 'innerText', 'textContent', 'open', 'currentTime', 'duration', 'paused', 'playbackRate', 'naturalWidth', 'clientWidth', 'contentRect', 'scrollY', 'innerWidth', 'online', 'activeElement', 'fullscreenElement', 'focused', 'foo', 'Value'];
	const VOIDS = new Set(['input', 'img']);
	for (const n of names) {
		for (const e of elements) {
			const name = e.split(' ')[0];
			const special = name.startsWith('svelte:');
			const alt = name === 'img' ? ' alt="a"' : '';
			const el = special && name !== 'svelte:element' ? `<${e} bind:${n}={v} />` : VOIDS.has(name) ? `<${e}${alt} bind:${n}={v}>` : `<${e} bind:${n}={v}></${name}>`;
			add('bind', { source: RUNES + el + '\n', spec: ['bind.target.unknown-name'], description: `bind:${n} on <${e}>` });
		}
	}
	const others = ['<Comp bind:value={v} />', '<Comp bind:this={v} />', '{#each [[1]] as [a, ...rest]}<input bind:value={rest}>{/each}', '{#each [{ a: 1 }] as { a, ...rest }}<input bind:value={rest.a}>{/each}', '{#each [[1]] as [a, ...rest]}<input bind:value={a}>{/each}'];
	for (const o of others) add('bind', { source: RUNES.replace('</script>', "\timport Comp from './Comp.svelte';\n</script>") + o + '\n', spec: ['bind.target.unknown-name'], description: `bindings on components and each rest elements: ${o}` });
}

// ---- style sheets (sec-style-early-errors-list) ----------------------------------------------------
{
	const rules = [
		':global { p { color: red; } }', ':global { color: red; }', ':global.a { p { color: red; } }', ':global .a { color: red; }',
		'p :global { span { color: red; } }', 'p > :global { span { color: red; } }', ':global, p { color: red; }', ':global { } p { color: red; }',
		'p, :global { span { color: red; } }', ':global(.a), :global(.b) { color: red; }', ':global(.a, .b) { color: red; }', ':global(.a .b) { color: red; }',
		':global(.a) p { color: red; }', 'p :global(.a) { color: red; }', 'p:global(.a) { color: red; }', ':global(.a)p { color: red; }', '.a:global(p) { color: red; }',
		':global(p).a { color: red; }', ':global(div)span { color: red; }', 'p :global(.a) span { color: red; }', ':global(p) :global(span) { color: red; }',
		':is(:global(.a)) { color: red; }', ':not(:global(p)) { color: red; }', ':global(:is(.a, .b)) { color: red; }', 'p:has(:global(.a)) { color: red; }',
		'& { color: red; }', 'p & { color: red; }', 'p { & span { color: red; } }', 'p { :global(&) { color: red; } }', ':global(&) { color: red; }',
		'p { &.a { color: red; } }', ':global { & p { color: red; } }', ':global { &.a { color: red; } }',
		'> p { color: red; }', '+ p { color: red; }', 'p { > span { color: red; } }', '~ :global(p) { color: red; }',
		'@media (min-width: 1px) { :global { p { color: red; } } }', '@media (min-width: 1px) { & { color: red; } }', 'p { @media (min-width: 1px) { & { color: red; } } }',
		':global p { color: red; }', ':global > p { color: red; }', ':global.a { color: red; }', ':global :global { color: red; }', 'p :global :global { color: red; }',
		':global(.a):global(.b) { color: red; }', ':global(.a)::before { color: red; }', 'p::before :global(.a) { color: red; }', ':root :global(p) { color: red; }',
		':global(*) { color: red; }', ':global(.a) * { color: red; }', '* { color: red; }', ':global(.a) { p { color: red; } }', ':global(.a) { :global { p { color: red; } } }',
		'p:is(:global(.a) span) { color: red; }', ':global(p:is(.a)) span { color: red; }', 'p :global(.a):is(span) { color: red; }',
		':global(.a, .b) span { color: red; }', ':is(:global(.a, .b)) { color: red; }', 'p :global.a { span { color: red; } }', 'p :global span { color: red; }',
		':global.a.b { span { color: red; } }', 'p :global :global(.a) { color: red; }', ':global(.a):global { span { color: red; } }', 'p :global > span { color: red; }',
		':global(.a) :global { span { color: red; } }', 'p :global { :global { span { color: red; } } }'
	];
	for (const r of rules) add('css', { source: `<p class="a"><span>x</span></p>\n\n<style>\n\t${r}\n</style>\n`, spec: ['css.global.placement'], description: `the style rule ${r}` });
}

// ---- template tags (chapter 10) ------------------------------------------------------------------
{
	const tags = [
		'{@render s()}', '{@render s?.()}', '{@render (s)()}', '{@render s.call(null)}', '{@render s.apply(null, [])}', '{@render s.bind(null)()}', '{@render s?.call(null)}', '{@render (s.call)(null)}',
		'{@render s(...[])}', '{@render s(1, ...[])}', '{@render a.b()}', '{@render [s][0]()}', '{@render (0, s)()}',
		'{@debug x}', '{@debug x, v}', '{@debug}', '{@debug x.y}', '{@debug x[0]}', '{@debug (x)}', '{@debug x()}', '{@debug x, (v)}', '{@debug ((x)), v}', '{@debug (x, v)}', '{@debug x, (v.y)}',
		'{#if true}{@const a = 1}{a}{/if}', '{#if true}{@const a = 1, b = 2}{a}{b}{/if}', '{#if true}{@const a = (1, 2)}{a}{/if}', '{#if true}{@const { a, b } = x}{a}{b}{/if}',
		'{#snippet t(...a)}{a}{/snippet}{@render t()}', '{#snippet t(a, ...b)}{a}{b}{/snippet}{@render t()}', '{#snippet t(a = 1)}{a}{/snippet}{@render t()}'
	];
	const script = '<script>\n\tlet { x } = $props();\n\tconst a = { b() {} };\n\tconst v = 1;\n</script>\n\n{#snippet s()}x{/snippet}\n';
	for (const t of tags) add('tag', { source: script + t + '\n', spec: ['tag.render.call'], description: `the template tag ${t}` });
	const legacy = ['{#if true}{@const a = b}{@const b = a}{a}{/if}', '{#if true}{@const a = b + 1}{@const b = 1}{a}{/if}', '{#if true}{@const a = 1}{@const b = a}{b}{/if}', '{#if true}{@const a = c}{@const b = a}{@const c = b}{a}{/if}'];
	for (const t of ['{@render s}', '{@render (s)}', '{@render s()()}', '{@render a.b}']) add('tag', { source: script + t + '\n', spec: ['tag.render.call'], description: `the template tag ${t}` });
	for (const t of legacy) add('tag', { source: '<script>\n\texport let x;\n</script>\n\n{x}\n' + t + '\n', spec: ['tag.const.cycle'], description: `{@const} tags in legacy mode: ${t}` });
}

// ---- markup names and forms (chapter 02) -------------------------------------------------------------
{
	const items = [
		'<div a"b="x">y</div>', "<div a'b=\"x\">y</div>", '<div a=b="x">y</div>', '<div a<b="x">y</div>', '<div 1a="x">y</div>', '<div -a="x">y</div>', '<div a.b="x">y</div>',
		'<div xlink:href="x">y</div>', '<div a:b:c="x">y</div>', '<div a:b="x">y</div>', '<my-el a:b:c="x">y</my-el>',
		'<div className="a">y</div>', '<div htmlFor="a">y</div>', '<div classname="a">y</div>', '<my-el className="a">y</my-el>',
		'<div title="{x}">y</div>', '<div title="a{x}">y</div>', '<Comp title="{x}" />', '<my-el title="{x}">y</my-el>', '<svelte:element this="div" title="{x}">y</svelte:element>',
		'<div />', '<span />', '<p />', '<input />', '<my-el />', '<svg><path /></svg>', '<Comp />', '<svelte:element this="div" />', '<textarea />',
		'<svelte:foo>y</svelte:foo>', '<svelte:window />', '<svelte:Window />'
	];
	const script = "<script>\n\timport Comp from './Comp.svelte';\n\tlet { x } = $props();\n</script>\n\n";
	for (const i of items) add('markup', { source: script + i + '\n', spec: ['markup.attribute.name'], description: `the markup ${i}` });
	const legacy = ['<div title="{x}">y</div>', '<div />', '<div className="a">y</div>'];
	for (const i of legacy) add('markup', { source: '<script>\n\texport let x;\n</script>\n\n' + i + '\n', spec: ['markup.attribute.name'], description: `the markup ${i} in legacy mode` });
	const lower = ["<script>\n\timport comp from './Comp.svelte';\n</script>\n\n<comp />\n", "<script>\n\timport comp from './Comp.svelte';\n</script>\n\n<comp></comp>\n", "<script>\n\tfunction comp() {}\n</script>\n\n<comp>y</comp>\n"];
	for (const s of lower) add('markup', { source: s, spec: ['markup.component.name'], description: 'a lowercase name bound to a component' });
}

// ---- TypeScript (sec-typescript-early-errors) ------------------------------------------------------------
{
	const stmts = [
		'enum A { B }', 'const enum A { B }', 'declare enum A { B }', 'class A { constructor(private b: number) {} }', 'class A { constructor(readonly b: number) {} }',
		'class A { accessor b = 1; }', 'class A { @d b = 1; }', 'namespace N { export const a = 1; }', 'namespace N { export type T = number; }', 'declare namespace N { function f(): void; }',
		'declare global { interface W {} }', 'module M { export const a = 1; }', 'type T = number;', 'interface I { a: number }', 'let a: number = 1;', 'function f<T>(a: T): T { return a; }',
		'abstract class A {}', 'const a = 1 as number;', 'const a = <number>1;',
		'namespace N { export type T = number; namespace M { export interface I {} } }', 'namespace N { namespace M { export const a = 1; } }', 'namespace N { export declare const a: number; }'
	];
	for (const s of stmts) add('ts', { source: `<script lang="ts">\n\tfunction d(..._: any[]) {}\n\t${s}\n</script>\n\n<p>x</p>\n`, spec: ['ts.feature.invalid'], description: `the TypeScript statement ${s}` });
	for (const s of ['{(() => { enum A { B } return 1; })()}', '{((a: number) => a)(1)}']) add('ts', { source: `<script lang="ts">\n</script>\n\n<p>${s}</p>\n`, spec: ['ts.feature.invalid'], description: `TypeScript in a template expression: ${s}` });
}

// ---- bidirectional control characters and svelte-ignore words (sec-svelteignorecodes) --------------------------
{
	const B = '‮';
	const items = [
		`<p>a${B}b</p>`, `<p title="a${B}b">x</p>`, `<p>{'a${B}b'}</p>`, `<p>{\`a${B}b\`}</p>`, `<!-- svelte-ignore bidirectional_control_characters -->\n<p>a${B}b</p>`,
		`<!-- svelte-ignore bidirectional_control_characters -->\na${B}b`, `<p>a⁦b⁩</p>`, `<p>a‏b</p>`
	];
	for (const i of items) add('bidi', { source: '<script>\n\tlet { x } = $props();\n</script>\n\n' + i + '\n', spec: ['source.bidi.warning'], description: 'bidirectional control characters in the template' });
	add('bidi', { source: `<script>\n\tconst a = 'a${B}b';\n</script>\n\n<p>{a}</p>\n`, spec: ['source.bidi.warning'], description: 'a bidirectional control character in a script literal' });
	add('bidi', { source: `<script>\n\t// svelte-ignore bidirectional_control_characters\n\tconst a = 'a${B}b';\n</script>\n\n<p>{a}</p>\n`, spec: ['source.bidi.warning'], description: 'an ignored bidirectional control character in a script literal' });
	const words = ['foo', 'element_invalid_self_closing_tag', 'a11y-missing-attribute', 'a11y_missing_attribute', 'missing-declaration', 'unused-export-let', 'module-script-reactive-declaration', 'css-unused-selector', 'non-top-level-reactive-declaration', 'avoid-mouse-events-on-document', 'empty-block', 'foo bar', 'foo, bar', 'state_referenced_locally', 'options_removed_hydratable', 'reactive-component', 'invalid-rest-eachblock-binding'];
	for (const runes of [true, false]) {
		for (const w of words) {
			const head = runes ? '<script>\n\tlet { x } = $props();\n</script>\n\n' : '<script>\n\texport let x;\n</script>\n\n';
			add('ignore', { source: `${head}<!-- svelte-ignore ${w} -->\n<p>{x}</p>\n`, spec: ['markup.ignore.unknown-code'], description: `the svelte-ignore word ${w} in ${runes ? 'runes' : 'legacy'} mode` });
		}
	}
	add('ignore', { source: '<script>\n\tlet { x } = $props();\n\t// svelte-ignore foo\n\tconst a = 1;\n</script>\n\n<p>{a}{x}</p>\n', spec: ['markup.ignore.unknown-code'], description: 'a svelte-ignore comment in a script' });
	add('ignore', { source: '<p class="a">x</p>\n\n<style>\n\t/* svelte-ignore foo */\n\t.a { color: red; }\n</style>\n', spec: ['markup.ignore.unknown-code'], description: 'a svelte-ignore comment in a style sheet' });
	// JavaScript svelte-ignore comments in template expressions (sec-svelte-ignore-evaluation) and
	// trailing comments (markup.ignore.script-trailing, at the reference level)
	const R = '<script>\n\tlet { x } = $props();\n';
	const js = [
		[R + '</script>\n\n<p>{/* svelte-ignore foo */ 1}{x}</p>\n', ['markup.ignore.script', 'markup.ignore.unknown-code'], 'a svelte-ignore comment before the expression of an expression tag'],
		[R + '</script>\n\n<p>{1 /* svelte-ignore foo */}{x}</p>\n', ['markup.ignore.script', 'markup.ignore.no-node'], 'a svelte-ignore comment at the end of the expression of an expression tag precedes no node'],
		[R + '</script>\n\n<button onclick={() => {\n\t// svelte-ignore foo\n\tconsole.log(x);\n}}>b</button>\n', ['markup.ignore.script', 'markup.ignore.unknown-code'], 'a svelte-ignore comment inside a function in an attribute value'],
		[R + `</script>\n\n<p>{/* svelte-ignore bidirectional_control_characters */ 'a${B}b'}{x}</p>\n`, ['markup.ignore.script', 'text.warning.bidi-js'], 'a svelte-ignore comment before a string literal of a template expression'],
		[R + `</script>\n\n<!-- svelte-ignore bidirectional_control_characters -->\n<p>{'a${B}b'}{x}</p>\n`, ['markup.ignore.suppress', 'text.warning.bidi-js'], 'an HTML svelte-ignore comment applies to the string literals of the expressions inside the element'],
		[R + '\tfunction f(a) {}\n\tf(/* svelte-ignore foo */);\n</script>\n\n<p>{x}</p>\n', ['markup.ignore.script', 'markup.ignore.no-node'], 'a svelte-ignore comment that precedes no node'],
		[R + '\tlet a = 1; /* svelte-ignore foo */ let b = 2;\n</script>\n\n<p>{a}{b}{x}</p>\n', ['markup.ignore.script-trailing'], 'a svelte-ignore comment after a statement on the same line is a trailing comment', 'reference'],
		[R + '\tlet a = 1, /* svelte-ignore foo */ b = 2;\n</script>\n\n<p>{a}{b}{x}</p>\n', ['markup.ignore.script-trailing'], 'a svelte-ignore comment after a comma is a trailing comment', 'reference'],
		[R + '\tconst a = 1;\n\t/* svelte-ignore foo */ const b = 2;\n</script>\n\n<p>{a}{b}{x}</p>\n', ['markup.ignore.script-trailing', 'markup.ignore.unknown-code'], 'a svelte-ignore comment after a line terminator precedes the next statement', 'reference'],
		[R + `\tconst a = 1; // svelte-ignore bidirectional_control_characters\n\tconst b = 'a${B}b';\n</script>\n\n<p>{a}{b}{x}</p>\n`, ['markup.ignore.script-trailing', 'text.warning.bidi-js'], 'a trailing svelte-ignore comment does not apply to the next statement', 'reference'],
		['<script>\n\tlet a = $state(1); // svelte-ignore non_reactive_update\n\tlet count = 0;\n</script>\n\n<button onclick={() => count++}>{count}{a}</button>\n', ['markup.ignore.script-trailing', 'markup.ignore.script'], 'a trailing svelte-ignore comment does not suppress a warning of the next declaration', 'reference'],
		['<script>\n\tlet a = $state(1);\n\t// svelte-ignore non_reactive_update\n\tlet count = 0;\n</script>\n\n<button onclick={() => count++}>{count}{a}</button>\n', ['markup.ignore.script-trailing', 'markup.ignore.script'], 'a svelte-ignore comment on its own line suppresses a warning of the next declaration', 'reference']
	];
	for (const [source, spec, description, level] of js) add('ignore-js', { source, spec, pick: 'own', fixed: true, ...(level ? { level } : {}), description });
}

// ---- runes in legacy mode (state.rune.invalid-usage) ----------------------------------------------------------
{
	const stmts = ['let a = $state(0);', 'let a = $derived(1);', 'let { a } = $props();', 'let a = $state.raw(0);', 'const a = $state;', 'let $state = 1;'];
	for (const s of stmts) add('rune', { source: `<script module>\n\t${s}\n</script>\n\n<p>x</p>\n`, co: { runes: false }, spec: ['state.rune.invalid-usage'], description: `the statement ${s} in the module script of a component compiled with runes: false` });
	for (const s of stmts) add('rune', { source: `<script>\n\t${s}\n</script>\n\n<p>x</p>\n`, co: { runes: false }, spec: ['state.rune.invalid-usage'], description: `the statement ${s} in a component compiled with runes: false` });
}

// ---- custom renderers (sec-custom-renderer-attribute, sec-custom-renderer-early-errors) ---------------
{
	const items = [
		['<svelte:options customRenderer="pkg" />\n\n<p>x</p>\n', {}],
		['<svelte:options customRenderer="pkg" />\n\n<p>x</p>\n', { experimental: { customRenderer: true } }],
		['<svelte:options customRenderer={null} />\n\n<p>x</p>\n', { experimental: { customRenderer: 'pkg' } }],
		['<script>\n\tlet { x } = $props();\n</script>\n\n<p>{@html x}</p>\n', { experimental: { customRenderer: 'pkg' } }],
		['<script>\n\tlet { x } = $props();\n</script>\n\n<p>{@html x}</p>\n', {}],
		['<svelte:options customRenderer="pkg" />\n\n<script>\n\tlet { x } = $props();\n</script>\n\n<p>{@html x}</p>\n', { experimental: { customRenderer: true } }]
	];
	for (const [source, co] of items) add('renderer', { source, co, spec: ['options.custom-renderer.attribute'], description: `a custom renderer with the compile options ${JSON.stringify(co)}` });
}

// ---- the requirements that the suite cites for each code ---------------------------------------
function specOf(known) {
	/** @type {Map<string, Map<string, number>>} */
	const counts = new Map();
	const walkDir = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) {
				if (!e.name.startsWith('90-formal')) walkDir(p);
			} else if (e.name === 'test.js') {
				const t = fs.readFileSync(p, 'utf8');
				const spec = /spec:\s*(\[[^\]]*\])/.exec(t);
				if (!spec) continue;
				let ids;
				try {
					ids = JSON.parse(spec[1].replace(/'/g, '"'));
				} catch {
					continue;
				}
				const codes = [...(/error:\s*\{\s*['"]?code['"]?\s*:\s*['"]([a-z0-9_]+)['"]/.exec(t)?.slice(1) ?? [])];
				const ws = /warnings:\s*(\[[^\]]*\])/.exec(t);
				if (ws) for (const m of ws[1].matchAll(/['"]([a-z0-9_]+)['"]/g)) codes.push(m[1]);
				for (const c of new Set(codes)) {
					if (!counts.has(c)) counts.set(c, new Map());
					for (const id of ids) counts.get(c).set(id, (counts.get(c).get(id) ?? 0) + 1);
				}
			}
		}
	};
	walkDir(SUITE);
	const best = new Map();
	// a requirement whose text names the code comes first, then the most frequent one
	const names = (c, id) => ((known.get(id) ?? '').includes('`' + c + '`') ? 1 : 0);
	for (const [c, m] of counts) best.set(c, [...m].filter(([id]) => known.has(id)).sort((a, b) => names(c, b[0]) - names(c, a[0]) || b[1] - a[1] || (a[0] < b[0] ? -1 : 1))[0]?.[0]);
	// a code whose cited requirements do not name it: a requirement that names it, if there is one
	for (const [c, id] of best) {
		if (names(c, id)) continue;
		const named = [...known.keys()].filter((k) => names(c, k)).sort((x, y) => (counts.get(c)?.get(y) ?? 0) - (counts.get(c)?.get(x) ?? 0) || (x < y ? -1 : 1));
		if (named.length) best.set(c, named[0]);
	}
	return { best, counts };
}

/** The requirement ids of the specification, with the text of each requirement, and the
 * requirement ids inside each clause (by the ids of the enclosing headings). */
function knownIds() {
	const ids = new Map();
	const sections = new Map();
	const walkDir = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walkDir(p);
			else if (e.name.endsWith('.md')) {
				const stack = [];
				for (const line of fs.readFileSync(p, 'utf8').split('\n')) {
					const h = /^(#+) .*\{#([^}]+)\}/.exec(line);
					if (h) {
						while (stack.length && stack[stack.length - 1][0] >= h[1].length) stack.pop();
						stack.push([h[1].length, h[2]]);
					}
					for (const m of line.matchAll(/\[\[req:([^\]]+)\]\]([^\n]*)/g)) {
						ids.set(m[1], m[2]);
						for (const [, sec] of stack) (sections.get(sec) ?? sections.set(sec, new Set()).get(sec)).add(m[1]);
					}
				}
			}
		}
	};
	walkDir(path.join(ROOT, 'spec'));
	return { ids, sections };
}

/** The requirements that define each code: those whose text names the code, those that its row
 * of Annex C cites (a clause by the requirements inside it), and those that the tests outside
 * 90-formal-* that expect the code cite. */
function candidates(known, sections, counts) {
	const out = new Map();
	const addTo = (c, id) => (out.get(c) ?? out.set(c, new Set()).get(c)).add(id);
	for (const [id, text] of known) for (const m of text.matchAll(/`([a-z0-9_]+)`/g)) addTo(m[1], id);
	for (const line of fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8').split('\n')) {
		const m = /^\| `([a-z0-9_]+)` \|[^|]*\|([^|]*)\|/.exec(line);
		if (!m) continue;
		for (const r of m[2].matchAll(/\[\[ref:([^\]]+)\]\]/g)) {
			if (known.has(r[1])) addTo(m[1], r[1]);
			for (const id of sections.get(r[1]) ?? []) addTo(m[1], id);
		}
	}
	for (const [c, m] of counts) for (const id of m.keys()) if (known.has(id)) addTo(c, id);
	return out;
}

// ---- decide and write -----------------------------------------------------------------------------
const { ids: known, sections } = knownIds();
const { best: specs, counts } = specOf(known);
const cand = candidates(known, sections, counts);
const fallbacks = [];
const uncovered = [];
for (const c of cases) for (const id of c.spec ?? []) if (!known.has(id)) throw new Error(`${c.name}: unknown requirement id ${id}`);
const warnings = warningCodes(ROOT);
const inputs = await a11yInputs(cases.map((c) => ({ source: c.source, co: c.co ?? {} })));
const kept = cases.map((c, i) => ({ c, input: inputs[i] })).filter((x) => x.input);
const filename = (c) => path.join(SUITE, DIR, c.name, 'main.svelte');
const res = spawnSync(EXE, ['check-codes'], { cwd: LEAN, input: JSON.stringify(kept.map(({ c, input }) => codesInput(input, c.source, c.co ?? {}, { filename: filename(c), warnings }))), maxBuffer: 1 << 30, encoding: 'utf8' });
if (res.status !== 0) throw new Error(`svelte-model check-codes failed: ${res.stdout?.slice(0, 2000)} ${res.stderr?.slice(0, 2000)}`);
const results = JSON.parse(res.stdout);
const files = [];
const stats = { 'compile-error': 0, 'compile-warning': 0, compile: 0, 'more than one error code': 0 };
const seen = new Set();
kept.forEach(({ c }, i) => {
	const r = results[i];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const errs = [...new Set(r.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code))];
	const ws = r.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).sort();
	if (errs.length > 1) {
		stats['more than one error code']++;
		return;
	}
	const kind = errs.length ? 'compile-error' : ws.length ? 'compile-warning' : 'compile';
	// the same source text and options give the same test
	const key = JSON.stringify([c.source, c.co ?? null]);
	if (seen.has(key)) return;
	seen.add(key);
	stats[kind]++;
	const codes = errs.length ? errs : [...new Set(ws)];
	// the requirements of the case that define each code (see `specFor`)
	let spec;
	if (c.pick === 'own') {
		spec = c.spec;
		for (const code of codes) if (!c.spec.some((id) => cand.get(code)?.has(id))) uncovered.push(`${c.name}: ${code} (${c.spec.join(', ')})`);
	} else if (!codes.length) spec = [c.spec[0]];
	else {
		spec = [];
		for (const code of codes) {
			const hits = c.spec.filter((id) => cand.get(code)?.has(id));
			if (hits.length) spec.push(...(c.pick === 'all' ? hits : [hits[0]]));
			else if (specs.get(code)) {
				spec.push(specs.get(code));
				fallbacks.push(`${c.name}: ${code} -> ${specs.get(code)}`);
			}
		}
		spec = [...new Set(spec)];
	}
	if (!spec.length || spec.some((id) => !known.has(id))) throw new Error(`${c.name}: no requirement id (${spec.join(', ')})`);
	const test = [
		'// Generated by tools/gen-lean-static-codes-tests.js from the Lean model of the compile codes',
		`// (formal/lean/SvelteStatic/CodesRules.lean, Annex D, \`check-codes\`; mode ${r.mode}). Do not edit: regenerate.`,
		"import { defineTest } from '#harness';",
		'',
		'export default defineTest({',
		`\tspec: ${JSON.stringify(spec)},`,
		`\tdescription: ${JSON.stringify(c.description + ' (generated from the Lean model)')},`,
		`\tkind: '${kind}',`,
...(c.level ? [`\tlevel: '${c.level}',`] : []),
		...(ws.includes('bidirectional_control_characters') ? ['\tisolate: true, // svelte 5.59.2 can miss the warning after an earlier compilation (sec-annex-f-bidi)'] : []),
		...(c.co && Object.keys(c.co).length ? [`\tcompileOptions: ${JSON.stringify(c.co)},`] : []),
		...(errs.length ? [`\terror: { code: ${JSON.stringify(errs[0])} }`] : [`\twarnings: ${JSON.stringify(ws)}`]),
		'});',
		''
	].join('\n');
	files.push([c.name, c.source, test]);
});

if (fallbacks.length) console.log(`codes cited from the suite because no requirement of the case defines them (${fallbacks.length}):\n  ${fallbacks.join('\n  ')}`);
if (uncovered.length) console.log(`codes of cases with their own requirements that none of them defines (${uncovered.length}):\n  ${uncovered.join('\n  ')}`);
console.log(`${cases.length} cases, ${kept.length} decided (${cases.length - kept.length} rejected by the Lean grammar): ${Object.entries(stats).map(([k, v]) => `${v} ${k}`).join(', ')}; ${files.length} tests`);
if (dry) process.exit(0);
if (clean) fs.rmSync(out, { recursive: true, force: true });
for (const [name, source, test] of files) {
	const dir = path.join(out, name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), source);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
}
