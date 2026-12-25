#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-03) for the syntax of the
 * special elements (sec-special-elements-syntax-grammar, sec-special-elements-legacy-syntax) from the Lean
 * model of the syntax (formal/lean/SvelteSyntax). `svelte-model ast-component` gives the syntax errors
 * (`syntaxErrorCmp`, the function that the theorems of Pkg16SpecialElements03Theorems.lean are about) and
 * `svelte-model ast` the abstract syntax (`Build.construct`):
 *
 * - accept-*: every name in the self-closing form, and with content and an end tag, with and without
 *   white space before the `>` of the end tag; the tests run, so they also show that what follows a
 *   self-closing element is not its content;
 * - boundary-*: a self-closing boundary with and without attributes in other constructs, followed by
 *   content (svelte-boundary.syntax-self-closing);
 * - end-tag-*: for every name, an end tag with the name in another case and one with a longer or shorter
 *   name; for `svelte:head`, also the end tags of other elements and no end tag, and for a boundary in
 *   other constructs, the end tag of the construct around it.
 *
 * The accepted forms satisfy the early errors of the elements (no children in window, document and
 * body, `this`, placement), so they are combined; each rejected form is a test of its own.
 *
 *   node tools/lean-packages/16-special-elements-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-16-special-elements-03');
const check = process.argv.includes('--check');

const HEAD = 'svelte-head.syntax';
const ELEMENT = 'svelte-element.syntax';
const BOUNDARY = 'svelte-boundary.syntax-self-closing';
const LEGACY = 'svelte-element.legacy-syntax';

/**
 * `code` (an error) or `specials` (the special elements of the abstract syntax in source order, as
 * "kind ending children") is the outcome that the requirements state, written by hand; it is compared
 * with the answer of the model.
 * @typedef {{ name: string, spec: string[], what: string, source: string, files?: Record<string, string>,
 *   code?: string, specials?: string[], html?: string, test?: string }} Case
 */
/** @type {Case[]} */
const cases = [];

// ---- accepted ---------------------------------------------------------------------------------------------
const CHILD = '<i>child</i><slot name="x" />\n';
const SCRIPT = `<script>
	import Child from './Child.svelte';
	export let nested = false;
</script>
`;
const ROOT_ONLY = [HEAD, ELEMENT];

cases.push({
	name: 'accept-self-closing',
	spec: [...ROOT_ONLY, BOUNDARY, LEGACY],
	what: 'Every special element may be self-closing, with or without white space before the />, and what follows is not its content',
	source: `${SCRIPT}
<svelte:window/><svelte:document /><svelte:body
/><svelte:head/>
<p>a</p><svelte:element this={'div'}/><p>b</p><svelte:boundary/><p>c</p>
<svelte:component this={Child}/><p>d</p>
{#if !nested}<svelte:self nested={true} /><p>e</p>{/if}
<Child><svelte:fragment slot="x"/></Child><p>f</p>
`,
	specials: ['window', 'document', 'body', 'head', 'element', 'boundary', 'component', 'self', 'fragment'].map((k) => `${k} selfClosing 0`),
	files: { 'Child.svelte': CHILD },
	html: ((/** @type {string} */ self) => {
		const body = (/** @type {string} */ inner) => `<p>a</p><div></div><p>b</p><p>c</p> <i>child</i><p>d</p> ${inner} <i>child</i><p>f</p>`;
		return body(`${body('')} ${self}`);
	})('<p>e</p>')
});

/** @param {string} space white space before the `>` of the end tags */
const pairs = (space) => `${SCRIPT}
<svelte:window></svelte:window${space}><svelte:document></svelte:document${space}><svelte:body></svelte:body${space}>
<svelte:head><meta name="pkg" content="yes" /></svelte:head${space}>
<svelte:element this={'div'}>a</svelte:element${space}><svelte:boundary><p>b</p></svelte:boundary${space}><p>c</p>
<svelte:component this={Child}></svelte:component${space}><p>d</p>
{#if !nested}<svelte:self nested={true}></svelte:self${space}><p>e</p>{/if}
<Child><svelte:fragment slot="x"><p>x</p></svelte:fragment${space}></Child><p>f</p>
`;
for (const [name, space, what] of [
	['accept-end-tag', '', 'Every special element may have content and an end tag'],
	['accept-end-tag-space', ' \n\t', 'Every special element may have white space before the > of its end tag']
])
	cases.push({
		name,
		spec: [...ROOT_ONLY, LEGACY],
		what,
		source: pairs(space),
		specials: ['window 0', 'document 0', 'body 0', 'head 1', 'element 1', 'boundary 1', 'component 0', 'self 0', 'fragment 1'].map((k) => k.replace(' ', ' endTag ')),
		files: { 'Child.svelte': CHILD },
		html: ((body) => body(`${body('')} <p>e</p>`))(
			(/** @type {string} */ inner) => `<div>a</div><p>b</p><p>c</p> <i>child</i><p>d</p> ${inner} <i>child</i><p>x</p><p>f</p>`
		),
		test: `		assert.equal(window.document.head.querySelectorAll('meta[name="pkg"][content="yes"]').length > 0, true);`
	});

cases.push({
	name: 'boundary-self-closing',
	spec: [BOUNDARY],
	what: 'A self-closing svelte:boundary has empty content in an element, an element whose end tag is omitted, a block, a component and another boundary, also after attributes that end in an expression or a quote',
	source: `<script>
	import Child from './Child.svelte';
	let failed = null;
</script>

<div><svelte:boundary />a</div>
<ul><li><svelte:boundary/>b<li>c</ul>
{#if true}<svelte:boundary {failed}/><b>d</b>{/if}
<Child><svelte:boundary onerror={() => {}}/><b>e</b></Child>
<svelte:boundary><svelte:boundary failed={null} /><b>f</b></svelte:boundary>
`,
	specials: ['boundary selfClosing 0', 'boundary selfClosing 0', 'boundary selfClosing 0', 'boundary selfClosing 0', 'boundary endTag 2', 'boundary selfClosing 0'],
	files: { 'Child.svelte': '<script>let { children } = $props();</script>{@render children()}\n' },
	html: '<div>a</div> <ul><li>b</li><li>c</li></ul> <b>d</b> <b>e</b> <b>f</b>'
});

// ---- rejected ---------------------------------------------------------------------------------------------
/**
 * The start tag and its content, with the text before and after the element.
 * @type {Array<[string, string, string, string, string, string, string]>}
 * name, spec, before, start tag and content, wrong end tag in another case, wrong end tag with another length, after
 */
const NAMES = [
	['head', HEAD, '', '<svelte:head><title>a</title>', 'svelte:Head', 'svelte:header', ''],
	['window', ELEMENT, '', '<svelte:window>', 'svelte:Window', 'svelte:win', ''],
	['document', ELEMENT, '', '<svelte:document>', 'svelte:DOCUMENT', 'svelte:doc', ''],
	['body', ELEMENT, '', '<svelte:body>', 'Svelte:body', 'svelte:bodyy', ''],
	['element', ELEMENT, '', '<svelte:element this={"div"}>a', 'svelte:Element', 'svelte:elem', ''],
	['boundary', ELEMENT, '', '<svelte:boundary>a', 'svelte:Boundary', 'svelte:boundary-', ''],
	['component', LEGACY, '<script>import Child from "./Child.svelte";</script>\n', '<svelte:component this={Child}>a', 'svelte:Component', 'svelte:comp', ''],
	['self', LEGACY, '{#if false}', '<svelte:self>a', 'svelte:Self', 'svelte:selfs', '{/if}'],
	['fragment', LEGACY, '<script>import Child from "./Child.svelte";</script>\n<Child>', '<svelte:fragment>a', 'svelte:Fragment', 'svelte:frag', '</Child>']
];
const CLOSING = 'element_invalid_closing_tag';
for (const [name, spec, before, open, other, length, after] of NAMES)
	for (const [kind, end, what] of [
		['case', other, 'in another case'],
		['length', length, 'that is longer or shorter']
	])
		cases.push({
			name: `end-tag-${name}-${kind}`,
			spec: [spec],
			what: `svelte:${name} is rejected with an end tag whose name is ${end}, ${what}`,
			source: `${before}${open}</${end}>${after}\n`,
			code: CLOSING
		});
/** @type {Array<[string, string, string, string, string]>} */
const OTHERS = [
	['head-special', HEAD, '<svelte:head></svelte:body>', CLOSING, 'svelte:head is rejected with the end tag of another special element'],
	['head-local-name', HEAD, '<svelte:head></head>', CLOSING, 'svelte:head is rejected with an end tag without the prefix svelte:'],
	['head-attribute', HEAD, '<svelte:head></svelte:head a>', 'expected_token', 'svelte:head is rejected with something other than white space before the > of its end tag'],
	['head-missing', HEAD, '<svelte:head><title>a</title>', 'block_unclosed', 'svelte:head is rejected without an end tag'],
	['boundary-in-element', ELEMENT, '<div><svelte:boundary>a</div>', CLOSING, 'svelte:boundary is rejected with the end tag of the element around it'],
	['boundary-in-omitted', ELEMENT, '<ul><li><svelte:boundary><p>a</svelte:Boundary></ul>', CLOSING, 'svelte:boundary in an element whose end tag is omitted is rejected with another end tag, with a regular element left open'],
	['boundary-second-end', BOUNDARY, '<svelte:boundary /></svelte:boundary>', CLOSING, 'A self-closing svelte:boundary has ended, so an end tag after it is rejected']
];
for (const [name, spec, source, code, what] of OTHERS) cases.push({ name: `end-tag-${name}`, spec: [spec], what, source: `${source}\n`, code });

const names = new Set(cases.map((c) => c.name));
if (names.size !== cases.length) throw new Error('two tests have the same name');

// ---- the answers of the model ----------------------------------------------------------------------------
/** The special elements in a value of the abstract syntax, in source order. @param {any} v @returns {string[]} */
function specials(v) {
	if (v === null || typeof v !== 'object') return [];
	if (Array.isArray(v)) return v.flatMap(specials);
	const own = v.form?.special ? [`${v.form.special.kind} ${v.ending} ${v.children.length}`] : [];
	return [...own, ...Object.values(v).flatMap(specials)];
}

const items = cases.map((c) => astItem(c.source));
const errors = await runAst(items, { command: { cmd: BIN, args: ['ast-component'], cwd: ROOT } });
const trees = await runAst(items, { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });

const header = `// Generated by tools/lean-packages/16-special-elements-03.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg16SpecialElements03Theorems.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of cases.entries()) {
	const code = errors[i].ok ? undefined : errors[i].error.code;
	const found = trees[i].ok ? specials(trees[i].component) : undefined;
	if (code !== c.code || trees[i].ok !== errors[i].ok || JSON.stringify(found) !== JSON.stringify(c.specials)) {
		console.error(`${c.name}: the model gives ${code ?? JSON.stringify(found)}, the requirement ${c.code ?? JSON.stringify(c.specials)}: ${JSON.stringify(c.source)}`);
		process.exitCode = 1;
	}
	const expect =
		c.code === undefined
			? `kind: 'runtime',\n\thtml: ${JSON.stringify(c.html)}${c.test ? `,\n\ttest({ assert, window }) {\n${c.test}\n\t}` : ''}`
			: `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(code)} }`;
	files.set(`${c.name}/main.svelte`, c.source);
	for (const [name, text] of Object.entries(c.files ?? {})) files.set(`${c.name}/${name}`, text);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

if (process.exitCode) process.exit();

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, text] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
}
for (const f of existing) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${cases.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
