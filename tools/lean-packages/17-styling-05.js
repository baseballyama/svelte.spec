#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-05) for pseudo-class arguments, nesting,
 * scoped elements and unused selectors (sec-css-unused-selector, sec-css-scoped-elements) from the Lean model
 * (`svelte-model css-unused`, formal/lean/SvelteStyle/Pkg17Styling05Command.lean), which runs `pruneU`,
 * `warnings` and `reported`, the definitions that the theorems of formal/lean/SvelteStyle/Pkg17Styling05*.lean
 * are about.
 *
 * Each case is a small template and a style sheet in which `!` stands before every complex selector that is
 * reported with css_unused_selector. The model decides: the script fails if the positions that it reports are
 * not those of the marks. A test sees only the number of warnings, so the cases with many reported selectors
 * have a partner without them. `@` in a style sheet is replaced by a declaration of its own, and the test
 * compares, for every element, the scope and the declarations that apply with those of the model; `outside`
 * lists elements that the test creates outside the component (the `class` of each ancestor, then its own).
 *
 * Not generated: a `:not(...)` whose arguments are never compared with an element, because another part of the
 * selector is global (the reference removes them and leaves `:not()`; reported by the package); and
 * `:root:has(...)` before another relative selector, which PruneStyleSheet compares only with the elements of the
 * component, so that `:root:has(b) p` is reported although it applies to every `p` (reported by the package).
 *
 *   node tools/lean-packages/17-styling-05.js           write the tests
 *   node tools/lean-packages/17-styling-05.js --check   compare them with the files, write nothing
 *
 * SVELTE_MODEL_BIN names another svelte-model than formal/lean/.lake/build/bin/svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-05');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- templates: source text and `SvelteStyle.Node` -------------------------------------------------

/** @typedef {{ html: () => string, json: () => any }} El */
let nextElement = 0;
/** An element, `p.a.b` for its name and classes. @param {string} name @param {...El} kids @returns {El} */
const el = (name, ...kids) => {
	const [tag, ...classes] = name.split('.');
	const attrs = classes.length ? [{ attr: { name: 'class', v: { text: { s: classes.join(' ') } } } }] : [];
	return {
		html: () => `<${tag}${classes.length ? ` class="${classes.join(' ')}"` : ''}>${kids.map((k) => k.html()).join('') || 'x'}</${tag}>`,
		json: () => ({ el: { id: nextElement++, tag, attrs, kids: kids.length ? kids.map((k) => k.json()) : ['text'] } })
	};
};
/** `{#if yes}...{:else}...{/if}`, of which the first branch is shown. @param {El} a @param {El} b @returns {El} */
const either = (a, b) => ({
	html: () => `{#if yes}${a.html()}{:else}${b.html()}{/if}`,
	json: () => ({ cond: { frags: [[a.json()], [b.json()]], pick: 0 } })
});
/** `{#each [1, 2] as _}...{/each}`. @param {...El} kids @returns {El} */
const twice = (...kids) => ({
	html: () => `{#each [1, 2] as _}${kids.map((k) => k.html()).join('')}{/each}`,
	json: () => ({ each: { body: kids.map((k) => k.json()), alt: null, count: 2 } })
});

// ---- cases -----------------------------------------------------------------------------------------

const IGNORE = '<!-- svelte-ignore css_unused_selector -->';
/**
 * @type {{ name: string, req: string[], what: string, els?: El[], css: string, before?: string, runes?: boolean,
 *   outside?: string[][] }[]}
 */
const CASES = [
	{
		name: 'has-descendant',
		req: ['css.analysis.has'],
		what: 'an argument of :has(...) might match a descendant, or with a leading combinator a child or a following sibling',
		els: [el('p', el('b', el('i.a'))), el('q.c'), el('u')],
		css: `
	p:has(i) { @ }
	p:has(b i) { @ }
	p:has(> b) { @ }
	p:has(.zz, .a) { @ }
	p:has(+ q) { @ }
	p:has(~ u) { @ }
	!p:has(q) { @ }
	!p:has(> i) { @ }
	!p:has(+ u) { @ }
	!p:has(p) { @ }
	!q:has(.c) { @ }
	!u:has(~ q) { @ }`
	},
	{
		name: 'has-dynamic',
		req: ['css.analysis.has'],
		what: 'an argument of :has(...) is searched in every branch of a block, and in the iterations of an each block',
		els: [el('p', either(el('b.a'), el('b.c'))), twice(el('q'), el('u'))],
		css: `
	p:has(.a) { @ }
	p:has(.c) { @ }
	u:has(+ q) { @ }
	!p:has(.a.c) { @ }
	!p:has(.a + .c) { @ }
	!u:has(+ u) { @ }`
	},
	{
		name: 'has-global-context',
		req: ['css.analysis.has', 'css.scope.mark'],
		what: 'in a global context the element itself is a candidate for the arguments of :has(...)',
		els: [el('p.a', el('b'))],
		css: `
	:root:has(.a) { @ }
	:global(.x):has(p) { @ }
	:global(.x) { &:has(.a) { @ } }
	:global(.x) p:has(.a) { @ }
	!p:has(.a) { @ }
	!:root:has(.zz) { @ }
	!:root:has(.zz) p { @ }`
	},
	{
		name: 'has-global-argument',
		req: ['css.analysis.has', 'css.unused.global'],
		what: 'an argument of :has(...) that is global makes it match; with a scoped part it does not by itself',
		els: [el('p')],
		css: `
	p:has(:global(.x)) { @ }
	p:has(.zz, :global(.x .y)) { @ }
	!p:has(:global(.x) .y) { @ }
	!q:has(:global(.x)) { @ }`
	},
	{
		name: 'is-where-match',
		req: ['css.analysis.is-where', 'css.unused.in-is'],
		what: 'an argument of :is(...) or :where(...) might match the element, is global, or has several relative selectors',
		els: [el('p.a', el('b.c'))],
		css: `
	p:is(.a) { @ }
	:where(b, .a) { @ }
	b:is(p .c) { @ }
	p:where(:global(.x)) { @ }
	p:is(.zz .z) { @ }
	b:where(p > q) { @ }
	p:is(:is(.a)) { @ }`
	},
	{
		name: 'is-where-none',
		req: ['css.analysis.is-where', 'css.unused.in-is'],
		what: 'no argument might match: the whole selector is reported, not its arguments',
		els: [el('p.a', el('b.c'))],
		css: `
	!p:is(.c) { @ }
	!:where(.d, q) { @ }
	!q:is(.a) { @ }
	!p:where(:is(.c, .z)) { @ }
	!b:is(p, .a) { @ }`
	},
	{
		name: 'in-is',
		req: ['css.unused.in-is', 'css.unused.warning'],
		what: 'an argument that might match no element is reported when the selector around it is used',
		els: [el('p.a', el('b.c'))],
		css: `
	p:is(!.x, .a, !q) { @ }
	:where(b:is(!.a, .c), !.y) { @ }
	p b:is(!:is(.v, .w), .c:where(!.u, b)) { @ }
	p:is(p:is(!.t, .a), !.s:is(.r)) { @ }`
	},
	{
		name: 'not-arguments',
		req: ['css.analysis.not'],
		what: ':not(...) never prevents a match and its arguments are never reported, at any depth',
		els: [el('p.a', el('b.c'))],
		css: `
	p:not(.a) { @ }
	p:not(.z) { @ }
	b:not(q, .z:is(.y)) { @ }
	b:not(p > .c) { @ }
	b:not(.y .z) { @ }
	:not(.z) > b { @ }
	p:is(:not(.zz)) { @ }`
	},
	{
		name: 'not-unused',
		req: ['css.analysis.not'],
		what: 'a selector with :not(...) is reported because of its other parts, without the arguments',
		els: [el('p.a', el('b.c'))],
		css: `
	!q:not(.a) { @ }
	!.z:not(.y, .x) { @ }
	!p:not(.z) > p { @ }`
	},
	{
		name: 'nesting-explicit',
		req: ['css.analysis.nesting'],
		what: 'an explicit nesting selector stands for the selectors of the parent rule',
		els: [el('p.a', el('b.c')), el('q.a')],
		css: `
	p {
		&.a { @ }
		& > b { @ }
		& + q { @ }
		!.zz &, !q + &, & { @ }
		!&.c { @ }
		!& q { @ }
		!b & { @ }
	}
	.c {
		p > & { @ }
		!q > & { @ }
	}`
	},
	{
		name: 'nesting-implicit',
		req: ['css.analysis.nesting'],
		what: 'a selector without a nesting selector is a descendant of the parent rule, or related by its leading combinator',
		els: [el('p.a', el('b.c', el('i'))), el('q.a')],
		css: `
	p {
		.c { @ }
		> b { @ }
		+ q { @ }
		b { i { @ } !q { @ } }
		!.a { @ }
		!> i { @ }
		!+ b { @ }
	}
	b, !.none-of-it {
		i { @ }
	}`
	},
	{
		name: 'nesting-list',
		req: ['css.analysis.nesting', 'css.unused.list-entry'],
		what: 'a nested selector is matched with every entry of the list of the parent rule, through several levels and at-rules',
		els: [el('p', el('b')), el('q', el('i'))],
		css: `
	p, q {
		b { @ }
		i { @ }
		@media all {
			& > b, !& > u { @ }
			!p { @ }
		}
		!&:is(.zz) { @ }
	}`
	},
	{
		name: 'nesting-global-parent',
		req: ['css.analysis.nesting-global-parent'],
		what: 'a nested selector that begins with & under a global selector is used, not reported, and kept',
		els: [el('p')],
		css: `
	:global(.x) {
		&.bar { @ }
		& .baz { @ }
		&:hover { @ }
		& { @ }
		!.zz &.foo, &.foo { @ }
	}`,
		outside: [['x bar'], ['bar'], ['x', 'baz'], ['x foo'], ['x']]
	},
	{
		name: 'nesting-global-parent-not',
		req: ['css.analysis.nesting-global-parent'],
		what: 'the rule does not cover a selector without &, a scoped pseudo-class after it, a parent with a scoped part, or & that is not first',
		els: [el('p')],
		css: `
	:global(.x) {
		!.z { @ }
		!&:is(.q) { @ }
		!&:has(.q) { @ }
		!b & { @ }
	}
	:global(.x) p {
		!&.bar { @ }
	}
	p {
		!&.bar { @ }
	}`
	},
	{
		name: 'nesting-global-parent-list',
		req: ['css.analysis.nesting-global-parent', 'css.unused.list-entry'],
		what: 'one entry of the list of the parent rule that is a single global selector is enough',
		els: [el('p')],
		css: `
	!.zz, :global(.x) {
		&.bar { @ }
	}
	:global(.x) :global(.y) {
		!&.bar { @ }
	}
	!.zz {
		:global(.x) { &.bar { @ } }
	}`,
		outside: [['x bar'], ['x', 'y bar']]
	},
	{
		name: 'mark-parts',
		req: ['css.scope.mark'],
		what: 'every element that takes part in a match bears the scope, and no other',
		els: [el('p', el('b', el('i')), el('u')), el('q', el('b')), el('s')],
		css: `
	p i { @ }
	q > b, !s > b { @ }`
	},
	{
		name: 'mark-dynamic',
		req: ['css.scope.mark'],
		what: 'each instance of a marked element bears the scope',
		els: [twice(el('p', either(el('b.a'), el('b'))), el('u'))],
		css: `
	p > .a { @ }
	u + p { @ }`
	},
	{
		name: 'mark-pseudo',
		req: ['css.scope.mark', 'css.analysis.has', 'css.analysis.not'],
		what: 'elements matched by the arguments of :has(...), and by a :not(...) with several relative selectors, bear the scope',
		els: [el('div', el('p', el('b')), el('q')), el('s', el('i')), el('u')],
		css: `
	p:has(b) { @ }
	i:not(.a .z) { @ }
	u:not(.a) { @ }`
	},
	{
		name: 'mark-none',
		req: ['css.scope.mark', 'css.unused.warning'],
		what: 'an element that no selector might match does not bear the scope',
		els: [el('p', el('b')), el('q')],
		css: `
	!b > p { @ }
	!p + b { @ }
	!.z p > b { @ }
	!p b.z { @ }
	!p:is(b, .z) { @ }
	q { @ }`
	},
	{
		name: 'warning-visits',
		req: ['css.unused.warning'],
		what: 'at-rules, nested rules and the selector of a global block rule are visited; keyframes, the arguments of other pseudo-classes and of pseudo-elements, and global blocks are not',
		els: [el('p', el('b'))],
		css: `
	@media all {
		!.a { @ }
		@supports (color: red) { p { !.b { @ } } }
	}
	@keyframes k { from { margin: 0 } 50% { margin: 1px } to { margin: 0 } }
	@-webkit-keyframes l { to { margin: 0 } }
	p:nth-child(1 of .c) { @ }
	b::part(.d) { @ }
	p:host-context(.e) { @ }
	p :global { .f { @ } .g:is(.h) { @ } }
	!.i :global { .j { @ } }
	:global { .k { @ } }`
	},
	{
		name: 'list-entry',
		req: ['css.unused.list-entry'],
		what: 'each entry of a list is reported by itself, whatever its place and the other entries',
		els: [el('p.a', el('b'))],
		css: `
	!q, p, !.b, !p > p, b { @ }
	p, !q { @ }
	!q, p { @ }
	!b p, !b.a, p.a { @ }`
	},
	{
		name: 'list-all',
		req: ['css.unused.list-entry'],
		what: 'a list of which no entry might match gives one warning for each',
		els: [el('p')],
		css: `
	!.a, !.b, !.c { @ }`
	},
	{
		name: 'list-context',
		req: ['css.unused.list-entry', 'css.analysis.has'],
		what: 'an entry of the list that makes the context global lets an argument of :has(...) match the element itself in another entry',
		els: [el('p.a')],
		css: `
	!p:has(p) { @ }
	!q, !p:has(p) { @ }
	:root, p:has(p) { @ }
	p:has(.a), !.z, :global(.x) { @ }`
	},
	{
		name: 'global-only',
		req: ['css.unused.global'],
		what: 'a global selector is never reported, in a list, in arguments and in nested rules, without any element',
		css: `
	:global(.x) { @ }
	:global(.x) :global(.y), :global(p > .z) { @ }
	:root, :root.dark { @ }
	:host { @ }
	:is(:global(.x), :global(.y)) { @ }
	::view-transition-old(root) { @ }
	:global(.v) { :global(.w) { @ } }`,
		outside: [['x'], ['x', 'y'], ['y'], ['v', 'w']]
	},
	{
		name: 'global-part',
		req: ['css.unused.global'],
		what: 'a :global(...) does not make a selector used that has a scoped part that might match nothing',
		els: [el('p')],
		css: `
	:global(.x) p { @ }
	p :global(.x) { @ }
	p:global(.x) { @ }
	!:global(.x) q { @ }
	!q :global(.x) { @ }
	!q:global(.x) { @ }
	!:global(.x) > .z > :global(.y) { @ }
	!:root:has(q) { @ }
	!:root.dark:has(.z) :global(.y) { @ }
	:root:has(p) :global(.y) { @ }`
	},
	{
		name: 'global-arguments',
		req: ['css.unused.global-arguments'],
		what: 'the arguments of a global or global-like relative selector are not reported, at any depth',
		els: [el('p')],
		css: `
	:root:is(.a) p { @ }
	:root:is(.b:is(.c), .d .e) p { @ }
	:host:not(.f):is(.g) p { @ }
	!:global(.x):is(.h) p { @ }
	p :global:is(.i) { @ }
	p:is(!.j, p) { @ }
	p:is(:root:is(.k) p, !.l) { @ }`
	},
	{
		name: 'global-arguments-empty',
		req: ['css.unused.global-arguments', 'css.unused.global'],
		what: 'the same without any element: a selector with a scoped part is reported, without the arguments',
		css: `
	:root:is(.a) { @ }
	!:global(.x):is(.h) { @ }
	!:root:is(.a) p { @ }
	!.z:is(.b) { @ }`
	},
	...[
		{ name: 'ignore', before: `${IGNORE}\n`, what: 'the comment before the style element suppresses every warning', on: true },
		{ name: 'ignore-legacy-code', before: '<!-- svelte-ignore css-unused-selector -->', what: 'in legacy mode the dashed code names the warning too', on: true },
		{ name: 'ignore-list', before: '<!--svelte-ignore a11y_autofocus, css_unused_selector (a reason)-->\n\n', runes: true, what: 'a list of codes separated by commas', on: true },
		{ name: 'ignore-list-legacy', before: '<!-- svelte-ignore a11y_autofocus css_unused_selector -->\n', what: 'in legacy mode the codes need no commas', on: true },
		{ name: 'ignore-list-ends', before: '<!-- svelte-ignore a11y_autofocus css_unused_selector -->\n', runes: true, what: 'in runes mode the list ends at the first word without a comma', on: false },
		{ name: 'ignore-text', before: `${IGNORE}\ntext\n`, what: 'text between the comment and the style element', on: false },
		{ name: 'ignore-element', before: `${IGNORE}\n<p class="z">x</p>\n`, what: 'an element between the comment and the style element', on: false },
		{ name: 'ignore-comment', before: `${IGNORE}\n<!-- a remark -->\n`, what: 'another comment between the comment and the style element', on: false },
		{ name: 'ignore-after-options', before: `<svelte:options />\n${IGNORE}\n`, what: 'the comment after a svelte:options element', on: true },
		{ name: 'ignore-options-between', before: `${IGNORE}\n<svelte:options />\n`, what: 'a svelte:options element between the comment and the style element', on: false },
		{ name: 'ignore-other-code', before: '<!-- svelte-ignore a11y_autofocus -->\n', what: 'a comment that names another code', on: false },
		{ name: 'ignore-not-directive', before: '<!-- css_unused_selector svelte-ignore css_unused_selector -->\n', what: 'a comment that does not begin with svelte-ignore', on: false }
	].map((c) => ({
		...c,
		req: ['css.unused.ignore'],
		css: c.on ? `\n\t.a { color: red; }\n\tp:is(.b, p), q { color: red; }` : `\n\t!.a { color: red; }\n\tp:is(!.b, p), !q { color: red; }`,
		els: [el('p')]
	}))
];

// ---- the model ------------------------------------------------------------------------------------

/** Properties whose computed value jsdom gives as declared, none of them inherited. @type {[string, string][]} */
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['border-bottom-style', 'dotted'],
	['border-left-style', 'dotted'],
	['float', 'left'],
	['clear', 'both'],
	['position', 'relative'],
	['table-layout', 'fixed'],
	['vertical-align', 'top'],
	['z-index', '3'],
	['margin-top', '3px'],
	['margin-right', '3px'],
	['margin-bottom', '3px'],
	['margin-left', '3px'],
	['padding-top', '3px'],
	['padding-right', '3px']
];

const cases = CASES.map((c) => {
	const applied = c.css.includes('@ }');
	let k = 0;
	let css = c.css.replaceAll('@ }', () => {
		if (k >= PROPS.length) throw new Error(`${c.name}: more rules than properties`);
		return `${PROPS[k++].join(': ')}; }`;
	});
	// `.probe` shows which elements bear the scope
	const els = [...(c.els ?? []), ...(applied && c.els ? [el('i', el('u.probe'))] : [])];
	if (applied && c.els) css += '\n\t.probe { outline-style: dotted; }';
	css += '\n';
	/** @type {number[]} */
	const marks = [];
	let sheet = '';
	for (const ch of css) {
		if (ch === '!') marks.push(sheet.length);
		else sheet += ch;
	}
	nextElement = 0;
	return { ...c, applied, props: PROPS.slice(0, k), sheet, marks, markup: els.map((e) => e.html()).join('\n'), template: els.map((e) => e.json()) };
});
/** @type {any[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-unused'], {
		input: JSON.stringify(
			cases.map((c) => ({
				before: c.before ?? '',
				content: c.sheet,
				template: c.template,
				literals: [],
				runes: !!c.runes,
				outside: c.outside ?? []
			}))
		),
		encoding: 'utf8'
	})
);

// ---- the tests ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	const fail = (/** @type {string} */ why) => {
		throw new Error(`${c.name}: ${why}: ${JSON.stringify(r)}`);
	};
	if (r.syntaxError || !r.distinct || r.errors.length) fail('not a style sheet of the model');
	if (JSON.stringify(r.reported) !== JSON.stringify(c.marks)) {
		const at = (/** @type {number[]} */ l) => l.map((i) => JSON.stringify(c.sheet.slice(i, i + 12))).join(' ');
		fail(`the model reports ${at(r.reported)} and the marks are at ${at(c.marks)}`);
	}
	const script = /\byes\b/.test(c.markup) ? '<script>\n\tconst yes = Date.now() > 0;\n</script>\n\n' : '';
	files.set(`${c.name}/main.svelte`, `${script}${c.markup ? `${c.markup}\n\n` : ''}${c.before ?? ''}<style>${c.sheet}</style>\n`);
	const warnings = JSON.stringify(Array(r.reported.length).fill('css_unused_selector'));
	const spec = JSON.stringify([...new Set([...c.req, ...(c.applied && c.els ? ['css.scope.mark'] : []), 'css.unused.warning'])]);
	const head = `// Generated by tools/lean-packages/17-styling-05.js from the Lean model of the unused selectors and the
// scoped elements (formal/lean/SvelteStyle/Pkg17Styling05*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
	const compileOptions = `compileOptions: { runes: ${!!c.runes} },\n\t`;
	const description = c.what[0].toUpperCase() + c.what.slice(1);
	if (!c.applied) {
		files.set(
			`${c.name}/test.js`,
			`${head}
export default defineTest({
	spec: ${spec},
	description: ${JSON.stringify(description)},
	kind: ${r.reported.length ? "'compile-warning'" : "'compile'"},
	${compileOptions}warnings: ${warnings}
});
`
		);
		return;
	}
	const names = c.props.map(([p]) => p);
	const only = (/** @type {string[]} */ l) => l.filter((p) => names.includes(p)).sort();
	files.set(
		`${c.name}/test.js`,
		`${head}
/** For each element, in document order: whether it bears the scope, and the properties that the rules give it. */
const expected = [
${r.applied.map((/** @type {any} */ a) => `\t${JSON.stringify({ scoped: a.scoped, props: only(a.props) })}`).join(',\n')}
];
/** For elements outside the component: the \`class\` of each ancestor and its own, and the properties that the rules give it. */
const outside = [${(c.outside ?? []).map((o, i) => `\n\t${JSON.stringify({ classes: o, props: only(r.outside[i]) })}`).join(',')}${c.outside ? '\n' : ''}];
/** Each rule of the style sheet sets one property, in order. */
const PROPS = ${JSON.stringify(Object.fromEntries(c.props))};

export default defineTest({
	spec: ${spec},
	description: ${JSON.stringify(`${description} (client and hydrate only: server rendering has no computed styles)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${warnings},

	test({ target, assert, window }) {
		const props = (el) => {
			const style = window.getComputedStyle(el);
			return Object.keys(PROPS).filter((p) => style.getPropertyValue(p) === PROPS[p]).sort();
		};
		const actual = [...target.querySelectorAll('*')].map((el) => {
			const applied = props(el);
			el.classList.add('probe');
			return { scoped: window.getComputedStyle(el).getPropertyValue('outline-style') === 'dotted', props: applied };
		});
		assert.deepEqual(actual, expected);
		for (const { classes, props: expected_props } of outside) {
			let el = window.document.body;
			for (const c of classes) {
				el = el.appendChild(window.document.createElement('i'));
				el.className = c;
			}
			assert.deepEqual(props(el), expected_props, classes.join(' > '));
		}
	}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	for (const [name, text] of files) {
		if (!found.includes(name)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(path.join(OUT, name), 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of found) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length} tests`);
}
