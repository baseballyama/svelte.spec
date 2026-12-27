#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-13) for namespaces (sec-namespaces: classification of
 * elements, InferFragmentNamespace, ElementNamespace, elements outside foreign content), the work package 02-markup-13,
 * from the Lean model (formal/lean/SvelteRender/Pkg02Markup13*.lean, Annex D).
 *
 * `svelte-model namespaces` lowers Page.svelte and the components that it uses and gives for the mount and for each update:
 * `html`, the DOM with the namespaces; `parser`, the layout that the HTML parser gives this DOM (`parseL`); and `order`,
 * its elements and texts in document order. The abstract syntax is that of the Lean front end. A test mounts Page.svelte in
 * an `output` element of main.svelte and compares the DOM, or for elements outside foreign content and SVG elements without
 * an `svg` element in server output only the order (the namespace is implementation-defined), in each step; server mode compares the parsed server output. The
 * script checks `parser` against the parser of jsdom.
 *
 * Not in the tests, because the reference is known to differ or the namespace is implementation-defined (Annexes E and F):
 * a root fragment with both `svg` and `math`, dynamic content in elements of case 3 with `fragments: 'html'` and in
 * `annotation-xml` with an HTML encoding, and the children of an element whose classification is not its namespace. The model rejects content of svelte:head that has only SVG or only MathML elements.
 *
 *   node tools/lean-packages/02-markup-13.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { JSDOM } from 'jsdom';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-13';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const CHILD = '{@render children?.()}';

// the names of sec-namespace-classification: a table that the model does not share, so that it is checked too
const SPEC = fs.readFileSync(path.join(ROOT, 'spec/02-markup/11-namespaces.md'), 'utf8');
const table = (/** @type {string} */ what) => {
	const m = SPEC.match(new RegExp(`\\*\\*${what} element names?\\*\\*[^\`]*((?:\`[^\`]+\`[, and]*)+)`));
	if (!m) throw new Error(`no table of ${what} element names`);
	return [...m[1].matchAll(/`([^`]+)`/g)].map((x) => x[1]);
};
const branches = (/** @type {string[]} */ names) => names.map((n) => `{#if on}<${n}></${n}>{/if}`).join('');

/**
 * `source`: Page.svelte without its script; `comps`: the sources of other components. `steps`: the props of Page.svelte in
 * each step, as expressions; the other components get the props that their tags have. `order`: only the document order is
 * compared.
 * @typedef {{ name: string, spec: string[], what: string, source: string, comps?: Record<string, string>,
 *   steps: Record<string, string>[], modes?: string[], order?: boolean, compileOptions?: Record<string, string> }} Case
 */
const ALL = ['client', 'hydrate', 'server'];
/** @type {Case[]} */
const CASES = [
	{
		name: 'svg-names',
		spec: ['ns.svg-names', 'ns.root-inferred'],
		what: 'A block branch with one element is in the SVG namespace for each SVG element name, and not for the names in lowercase, a or title',
		source: branches([...table('SVG'), 'foreignobject', 'lineargradient', 'fegaussianblur', 'a', 'title', 'foo']),
		steps: [{ on: 'true' }],
		// the parser of jsdom lowercases feDropShadow
		compileOptions: { fragments: 'tree' }
	},
	{
		name: 'mathml-names',
		spec: ['ns.mathml-names', 'ns.root-inferred'],
		what: 'A block branch with one element is in the MathML namespace for each MathML element name, and not for other names',
		source: branches([...table('MathML'), 'mglyph', 'mfoo', 'annotation-xm']),
		steps: [{ on: 'true' }]
	},
	{
		name: 'a-title',
		spec: ['ns.svg-a-title'],
		what: 'An a or title element is an SVG element if its nearest enclosing regular element is one, through blocks, components, snippets, svelte:boundary and svelte:element, and an a element that is one itself',
		source: `<svg><g>{#if on}<a><rect></rect></a><title>t</title>{/if}</g><Child>{#key on}<a></a>{/key}</Child><a><g>{#if on}<title>u</title>{/if}</g>{#if on}<a></a>{/if}</a><svelte:boundary>{#if on}<a></a>{/if}</svelte:boundary><svelte:element this={tag}>{#if on}<title>w</title><a></a>{/if}</svelte:element></svg><div>{#if on}<a></a><title>v</title>{/if}<svg><foreignObject><p>{#if on}<a></a>{/if}</p></foreignObject></svg></div>`,
		steps: [{ on: 'true', tag: `'g'` }, { on: 'false', tag: `'g'` }, { on: 'true', tag: `'text'` }]
	},
	{
		name: 'a-children',
		spec: ['ns.svg-a-children', 'ns.root-inferred'],
		what: 'An a element without an enclosing element is an SVG element if a child is one, other than svg; in an HTML element its children do not count, but they do in a component there',
		source: `{#if on}<a><g></g></a>{/if}{#if on}<a><svg></svg></a>{/if}{#if on}<a>x{#if on}<g></g>{/if}</a>{/if}{#if on}<a><foo></foo></a>{/if}<p>{#if on}<a></a>{/if}</p><p><Child><a><rect></rect></a></Child></p>`,
		steps: [{ on: 'true' }, { on: 'false' }]
	},
	{
		name: 'children',
		spec: ['ns.element', 'ns.children-svg', 'ns.foreign-object', 'ns.children-mathml', 'ns.children-html', 'ns.svg-root-element', 'ns.nested-foreign'],
		what: 'The children of SVG elements are SVG elements, those of MathML elements MathML elements, those of foreignObject and other elements HTML elements; svg and math have their own namespaces in HTML content and the namespace of the parent in foreign content',
		source: `<div><rect></rect><g></g><foo></foo><mi></mi><svg><g><foo></foo><math></math><svg><rect></rect></svg><foreignObject><p>{v}</p><rect></rect><g></g><math><mrow><mi>x</mi><svg></svg><foo></foo></mrow></math><svg><circle></circle></svg></foreignObject><text>{v}</text><linearGradient><stop></stop></linearGradient><clipPath><path></path></clipPath></g></svg><math><msup><mi>{v}</mi><mn>2</mn></msup><g></g><rect></rect></math></div>`,
		steps: [{ v: '1' }, { v: '2' }],
		modes: ALL
	},
	{
		name: 'children-blocks',
		spec: ['ns.element', 'ns.children-svg', 'ns.children-mathml', 'ns.children-html', 'ns.root-inferred'],
		what: 'The elements of block branches in SVG, MathML and HTML elements, created on update',
		source: `<section><svg>{#each xs as x}<g>{x}{#if x > 1}<rect></rect>{/if}</g>{:else}<circle></circle>{/each}</svg><math>{#if on}<mi>{v}</mi><mrow></mrow>{:else}<mo>+</mo>{/if}</math><div>{#key v}<p>{v}</p>{#if on}<svg><path></path></svg>{:else}<math><mn>1</mn></math>{/if}{/key}</div></section>`,
		steps: [{ on: 'true', v: '1', xs: '[1, 2]' }, { on: 'false', v: '2', xs: '[]' }, { on: 'true', v: '3', xs: '[2]' }],
		modes: ALL
	},
	{
		name: 'annotation-xml',
		spec: ['ns.element', 'ns.children-mathml', 'ns.nested-foreign'],
		what: 'An svg element whose nearest enclosing regular element is an annotation-xml element is an SVG element, also through a block, and so is its content; the other elements there, and an svg element deeper in the MathML content, are MathML elements',
		source: `<div><math><semantics><annotation-xml><svg><g></g><math></math></svg><mi>{v}</mi></annotation-xml><annotation-xml>{#if on}<svg><rect></rect><text>{v}</text></svg>{/if}<mrow><svg></svg></mrow><foo></foo></annotation-xml></semantics></math></div>`,
		steps: [{ on: 'true', v: '1' }, { on: 'false', v: '2' }, { on: 'true', v: '3' }],
		modes: ALL
	},
	{
		name: 'root-text',
		spec: ['ns.root-inferred', 'ns.option'],
		what: 'In a root fragment whose elements are in blocks only, a text of ECMAScript white space such as U+00A0 does not count, so that the fragment is in the SVG namespace, which removes the space between two expression tags; with another text it is in the namespace of the option',
		source: `<A {on} {v} /><B {on} {v} />`,
		comps: {
			A: `<script>let { on, v } = $props();</script>{#if on}<g></g>{/if}\u00A0{v} {v}`,
			B: `<script>let { on, v } = $props();</script>{#if on}<g></g>{/if}\u00A0t{v} {v}`
		},
		steps: [{ on: 'true', v: '1' }, { on: 'false', v: '2' }],
		modes: ALL,
		order: true
	},
	{
		name: 'root-inferred',
		spec: ['ns.element', 'ns.root-inferred', 'ns.svg-root-element'],
		what: 'The namespace of a component root, of component children and of a snippet body: SVG or MathML when all elements are, also with text, HTML with another element, also in a block; with SVG and MathML elements that of the first, but HTML in a block branch',
		source: `<A {on} /><B {on} /><C {on} /><D {on} /><E {on} /><F {on} /><G /><H {on} /><Child><g></g>t<rect></rect></Child><Child><g></g><foo></foo></Child>{#snippet s()}<mi>x</mi><mo></mo>{/snippet}{@render s()}`,
		comps: {
			A: `<script>let { on } = $props();</script><g></g>text{on}{#if on}<rect></rect>{/if}`,
			B: `<script>let { on } = $props();</script><g></g>{#if on}<foo></foo>{/if}`,
			C: `<script>let { on } = $props();</script><mrow></mrow>{#if on}<mi></mi>{/if}`,
			D: `<script>let { on } = $props();</script><g></g><foo></foo><rect></rect>`,
			E: `<script>let { on } = $props();</script><rect></rect><mi></mi>`,
			F: `<script>let { on } = $props();</script><math></math>{#if on}<svg><g></g></svg>{/if}`,
			G: `<mi></mi><rect></rect>`,
			H: `<script>let { on } = $props();</script><p></p>{#if on}<rect></rect><mi></mi>{/if}`
		},
		steps: [{ on: 'true' }, { on: 'false' }]
	},
	{
		name: 'root-element-tag',
		spec: ['ns.root-inferred'],
		what: 'A svelte:element counts in the root fragment, component children and a snippet body by its static namespace: with the option namespace svg it keeps SVG elements in the SVG namespace, with an xmlns attribute of HTML it does not',
		source: `<g></g><svelte:element this={tag}></svelte:element><Child><rect></rect>{#if tag}<svelte:element this={tag}></svelte:element>{/if}</Child><A {tag} />{#snippet s()}<g></g><svelte:element this={tag}></svelte:element>{/snippet}{@render s()}`,
		comps: { A: `<script>let { tag } = $props();</script><g></g><svelte:element this={tag} xmlns="http://www.w3.org/1999/xhtml"></svelte:element>` },
		steps: [{ tag: `'circle'` }, { tag: `'path'` }],
		compileOptions: { namespace: 'svg' }
	},
	{
		name: 'root-element-html',
		spec: ['ns.element', 'ns.root-inferred'],
		what: 'Without a namespace option a svelte:element without an xmlns attribute counts as an HTML element, with one of SVG as an SVG element; its static namespace is that of its content',
		source: `<g></g><svelte:element this={tag}><rect></rect></svelte:element><Child><rect></rect><svelte:element this={tag} xmlns="http://www.w3.org/2000/svg"><rect></rect><foo></foo>{#if tag}<g></g>{/if}</svelte:element></Child>`,
		steps: [{ tag: `'circle'` }, { tag: `'path'` }]
	},
	{
		name: 'option',
		spec: ['ns.option'],
		what: 'The compile option is the namespace of the root fragment when no element decides it, which removes the space between two expression tags; an element or svelte:options decides otherwise',
		source: `{#if on}<g></g>{/if}x{v} {v}{#if on}{v} {v}{/if}<A {v} /><B {v} /><C {v} />`,
		comps: {
			A: `<script>let { v } = $props();</script><p>{v} {v}</p>{v} {v}`,
			B: `<svelte:options namespace="html" /><script>let { v } = $props();</script>{v} {v}`,
			C: `<script>let { v } = $props();</script>{#key v}{v} {v}{/key}`
		},
		steps: [{ on: 'true', v: '1' }, { on: 'false', v: '2' }],
		modes: ALL,
		order: true,
		compileOptions: { namespace: 'svg' }
	},
	{
		name: 'svelte-options',
		spec: ['ns.option'],
		what: 'The namespace of svelte:options is the namespace of the root fragment when no element decides it; without an option it is HTML',
		source: `x{v} {v}<A {v} /><B {v} /><C {v} />`,
		comps: {
			A: `<svelte:options namespace="svg" /><script>let { v } = $props();</script>{v} {v}{#if v}<g></g>{/if}y`,
			B: `<svelte:options namespace="svg" /><script>let { v } = $props();</script><p></p>{v} {v}`,
			C: `<svelte:options namespace="mathml" /><script>let { v } = $props();</script>{v} {v}`
		},
		steps: [{ v: '1' }, { v: '2' }],
		modes: ALL,
		order: true
	},
	{
		name: 'integration-points',
		spec: ['ns.foreign-breakout', 'ns.foreign-breakout.render'],
		what: 'Elements in desc, title and MathML text integration points are rendered with their content and the nodes after them in order, and updated, whatever their namespace is',
		source: `<div><svg><desc><b>{v}</b>{v}<i>a{#if on}<u>{v}</u>{/if}</i>{#if on}<rect></rect><em>{v}</em>{/if}c</desc><title><s>{v}</s></title><circle></circle></svg><math><mi><b>{v}</b><mglyph></mglyph>{v}</mi><mtext>{#each xs as x}<b>{x}</b>{x}{/each}<foo></foo></mtext><mo></mo></math></div>`,
		steps: [{ on: 'true', v: '1', xs: '[1, 2]' }, { on: 'false', v: '2', xs: '[3]' }],
		modes: ALL,
		order: true
	},
	{
		name: 'breakout-static',
		spec: ['ns.foreign-breakout', 'ns.foreign-breakout.render'],
		what: 'Elements whose names close foreign content, and font with a color attribute, are rendered with their content and the nodes after them in order',
		source: `<div><svg><path></path><b>x<i>y</i></b><rect></rect>z</svg><svg><g><font color="red">f</font>t</g><circle></circle></svg><math><mrow><span>s</span></mrow><mi>u</mi></math></div>`,
		steps: [{}],
		modes: ['client', 'server'],
		order: true
	},
	{
		name: 'breakout-dynamic',
		spec: ['ns.foreign-breakout', 'ns.foreign-breakout.render'],
		what: 'Elements whose names close foreign content are rendered with dynamic content, in blocks, components and snippets, with the nodes after them in order, and updated (with the DOM built node by node)',
		source: `<div><svg><g><b>{v}</b><rect></rect>{v}{#if on}<p>{v}</p>a{:else}<circle></circle><i>{v}</i>{/if}</g><Child><span>{v}</span>{v}</Child>{#each xs as x}<font size={x}>{x}</font><path></path>{x}{/each}</svg><math><mrow>{#snippet s(p)}<b>{p}</b>{p}{/snippet}{@render s(v)}<mi></mi></mrow><annotation-xml encoding="Application/XHTML+xml"><foo>{v}</foo><em>{v}</em>{v}</annotation-xml></math>{v}</div>`,
		steps: [{ on: 'true', v: '1', xs: `['1', '2']` }, { on: 'false', v: '2', xs: `['3']` }],
		modes: ['client', 'server'],
		order: true,
		compileOptions: { fragments: 'tree' }
	}
];

/** @type {string[]} */
const unexpected = [];
const lit = (/** @type {any} */ v) => JSON.stringify(v);
const scriptOf = (/** @type {string} */ s) => s.match(/<script>[^]*?<\/script>/)?.[0] ?? '';

/** The parameters of a snippet block without their parentheses, as the render commands read them. @param {any} value @returns {any} */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const params = out.snippetBlock?.b.parameters;
	if (params) params.text = params.text.replace(/^\((.*)\)$/s, '$1');
	return out;
}

const comps = (/** @type {Case} */ c) => Object.entries({ ...(c.comps ?? {}), ...(/<Child[ >]/.test(c.source) ? { Child: CHILD } : {}) });
const sources = CASES.flatMap((c) => [c.source, ...comps(c).map(([, s]) => s.replace(scriptOf(s), ''))]);
const asts = await runAst(sources.map((s) => astItem(s)));
let at = 0;
/** The fragment of the next source. @param {string} what */
const fragment = (what) => {
	const ast = asts[at++];
	if (!ast.component) unexpected.push(`${what}: ${lit(ast).slice(0, 300)}`);
	const { fragment = [], options = [] } = ast.component ?? {};
	return forRender([...options.map((/** @type {any} */ e) => ({ element: { e } })), ...fragment]);
};
const props = (/** @type {string[]} */ names) => names.map((name) => ({ name, default: null }));
const inputs = CASES.map((c) => ({
	main: 'Main',
	compileOptions: c.compileOptions?.namespace ? { namespace: c.compileOptions.namespace } : {},
	components: [
		{ name: 'Main', props: props(Object.keys(c.steps[0])), fragment: fragment(c.name) },
		...comps(c).map(([name, s]) => ({
			name,
			props: props(name === 'Child' ? ['children'] : [...(scriptOf(s).match(/\{ (.*) \}/)?.[1] ?? '').split(', ').filter(Boolean)]),
			fragment: fragment(`${c.name} ${name}`)
		}))
	],
	steps: c.steps.map((s) => Object.entries(s))
}));
/** @type {any[]} */
const results = JSON.parse(execFileSync(BIN, ['namespaces'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** The DOM as the model writes it: adjacent texts joined, comments left out, SVG and MathML tags prefixed. */
const CANON = `function canon(nodes) {
	let out = '';
	for (const n of nodes) {
		if (n.nodeType === 3) out += n.data.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
		else if (n.nodeType === 1) {
			const prefix = { 'http://www.w3.org/2000/svg': 'svg:', 'http://www.w3.org/1998/Math/MathML': 'math:' }[n.namespaceURI] ?? '';
			out += \`<\${prefix}\${n.localName}>\${canon(n.childNodes)}</\${prefix}\${n.localName}>\`;
		}
	}
	return out;
}`;
/** The elements and the texts in document order; texts with no element between them are joined. */
const ORDER = `function order(nodes, out = []) {
	for (const n of nodes) {
		if (n.nodeType === 1) {
			out.push(\`<\${n.localName.toLowerCase()}>\`);
			order(n.childNodes, out);
		} else if (n.nodeType === 3 && n.data !== '') {
			if (out.length && !out.at(-1).startsWith('<')) out.push(out.pop() + n.data);
			else out.push(n.data);
		}
	}
	return out;
}`;

const { document } = new JSDOM('').window;
/** The model's `parser` is what an HTML parser makes of `html` (the attributes in `<…>` are dropped). @param {string} source */
const parsed = (source) => {
	const t = document.createElement('div');
	t.innerHTML = source.replace(/(<\/?)(?:svg|math):/g, '$1');
	return new Function('nodes', `${CANON}\nreturn canon(nodes);`)(t.childNodes).replace(/ [a-z]+="[^"]*"/g, '');
};
const bare = (/** @type {string} */ html) => html.replace(/<([^<>\s]+)( [^<>]*)>/g, '<$1>');

/** @type {Map<string, string>} */
const files = new Map();
for (const [k, c] of CASES.entries()) {
	const res = results[k];
	const modes = c.modes ?? ['client'];
	if (res.error || res.steps.length !== c.steps.length || res.steps.some((/** @type {any} */ s) => typeof s.html !== 'string')) {
		unexpected.push(`${c.name}: ${lit(res).slice(0, 900)}`);
		continue;
	}
	if (modes.includes('server')) for (const s of res.steps) if (parsed(s.html) !== bare(s.parser)) unexpected.push(`${c.name}: the parser differs:\n  ${parsed(s.html)}\n  ${bare(s.parser)}`);
	// orderL_parse; the server output has the same DOM when nothing is outside foreign content (children_layout)
	if (!c.order && modes.includes('server') && res.steps.some((/** @type {any} */ s) => s.parser !== s.html)) unexpected.push(`${c.name}: elements outside foreign content: ${lit(res)}`);
	const names = Object.keys(c.steps[0]);
	const script = [...comps(c).map(([n]) => `import ${n} from './${n}.svelte';`), names.length ? `let { ${names.join(', ')} } = $props();` : ''].filter(Boolean);
	// no white space between the script and the template: the root fragment is the source of the model
	files.set(`${c.name}/Page.svelte`, `${script.length ? `<script>\n${script.map((l) => `\t${l}\n`).join('')}</script>` : ''}${c.source}`);
	for (const [n, s] of comps(c)) files.set(`${c.name}/${n}.svelte`, n === 'Child' ? `<script>\n\tlet { children } = $props();\n</script>${s}` : s);
	files.set(
		`${c.name}/main.svelte`,
		`<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
${c.steps.map((s) => `\t\t{ ${Object.entries(s).map(([n, v]) => `${n}: ${v}`).join(', ')} }`).join(',\n')}
	];
	let i = $state(0);
</script>
<output><Page${names.map((n) => ` ${n}={steps[i].${n}}`).join('')} /></output><button onclick={() => i++}>next</button>
`
	);
	const show = c.order ? 'order' : 'canon';
	const equal = c.order ? 'deepEqual' : 'equal';
	const parts = [];
	if (modes.includes('client'))
		parts.push(`	test({ target, assert, flushSync }) {
		const output = target.querySelector('output');
		for (const [i, dom] of steps.entries()) {
			if (i > 0) {
				target.querySelector('button').click();
				flushSync();
			}
			assert.${equal}(${show}(output.childNodes), dom, 'step ' + i);
		}
	}`);
	if (modes.includes('server'))
		parts.push(`	testServer({ html, assert }) {
		// the server output, read by the HTML parser
		const template = document.createElement('template');
		template.innerHTML = html;
		assert.${equal}(${show}(template.content.querySelector('output').childNodes), steps[0]);
	}`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/02-markup-13.js from the Lean model
// (formal/lean/SvelteRender/Pkg02Markup13*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** ${c.order ? 'The lowercase names of the elements and the texts in document order' : 'The DOM'} after the mount and after each update (\`svelte-model namespaces\`). */
const steps = [
${res.steps.map((/** @type {any} */ s) => `\t${lit(c.order ? s.order : bare(s.html))}`).join(',\n')}
];

${c.order ? '/** The elements and the texts in document order; texts with no element between them are joined. */' : '/** The DOM as the model writes it: adjacent texts joined, comments left out, SVG and MathML tags prefixed. */'}
${c.order ? ORDER : CANON}

export default defineTest({
	spec: ${lit(c.spec)},
	description: ${lit(`${c.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${lit(modes)},
${c.compileOptions ? `	compileOptions: ${lit(c.compileOptions)},\n` : ''}${parts.join(',\n')}
});
`
	);
}
if (unexpected.length) {
	console.error(unexpected.join('\n'));
	process.exit(1);
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written`);
}
