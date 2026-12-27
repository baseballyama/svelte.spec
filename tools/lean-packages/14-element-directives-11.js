#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-14-element-directives-11) for `class:` and `style:`
 * directives in the detection of unused selectors (sec-class-directive-css, sec-style-directive-css) from the
 * Lean model: `svelte-model css-unused` runs `pruneU` and `warnings`, the definitions that the theorems of
 * formal/lean/SvelteStyle/Pkg14ElementDirectives11.lean are about.
 *
 * In a case, `!` stands before every complex selector that is reported with css_unused_selector. The model
 * decides: the script fails if the positions that it reports are not those of the marks. A test sees only the
 * number of warnings, so no selector is reported in a `-used` test, and every rule has a reported one in an
 * `-unused` test.
 *
 *   node tools/lean-packages/14-element-directives-11.js           write the tests
 *   node tools/lean-packages/14-element-directives-11.js --check   compare them with the files, write nothing
 *
 * SVELTE_MODEL_BIN names another svelte-model than formal/lean/.lake/build/bin/svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-14-element-directives-11');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- templates: source text and `SvelteStyle.Node` -------------------------------------------------

/** @typedef {{ html: string, json: any }} Part */
/** `class:name={on}`. @param {string} name @param {boolean} [on] @returns {Part} */
const cls = (name, on = false) => ({ html: `class:${name}={${on}}`, json: { classDir: { name, on } } });
/** `class:name`, with a variable of the script. @param {string} name @returns {Part} */
const short = (name) => ({ html: `class:${name}`, json: { classDir: { name, on: true } } });
/** A `style:` directive. @param {string} name @param {string} source @returns {Part} */
const sty = (name, source) => ({ html: source, json: { styleDir: { name } } });
/** A static attribute. @param {string} name @param {string} s @returns {Part} */
const attr = (name, s) => ({ html: `${name}="${s}"`, json: { attr: { name, v: { text: { s } } } } });

let nextElement = 0;
/** @typedef {{ html: () => string, json: () => any }} El */
/** An element; `svelte:element` renders a `u`. @param {string} tag @param {Part[]} attrs @param {...El} kids @returns {El} */
const el = (tag, attrs, ...kids) => ({
	html: () => {
		const own = [...(tag === 'svelte:element' ? ['this={name}'] : []), ...attrs.map((a) => a.html)];
		return `<${[tag, ...own].join(' ')}>${kids.map((k) => k.html()).join('') || 'x'}</${tag}>`;
	},
	json: () => {
		const common = { id: nextElement++, attrs: attrs.map((a) => a.json), kids: kids.length ? kids.map((k) => k.json()) : ['text'] };
		return tag === 'svelte:element' ? { dyn: { rt: 'u', ...common } } : { el: { tag, ...common } };
	}
});

// ---- cases -----------------------------------------------------------------------------------------

/** @type {{ name: string, req: string, what: string, els: El[], css: string[] }[]} */
const CASES = [
	{
		name: 'class-used',
		req: 'class.css',
		what: 'a selector .n that matches otherwise is not reported for an element with class:n, whatever the condition, the other attributes and directives, and the place of .n in the selector',
		els: [
			el('p', [attr('class', 'z'), cls('a'), cls('b', true), short('on')], el('b', [cls('c-d')], el('i', []))),
			el('q', [cls('e'), attr('class', 'y')]),
			el('svelte:element', [cls('f')])
		],
		css: [
			'.a', 'p.a', '.b', '.on', '.a.b.z:hover', '[class].a', '.e', '.e.y', '.f', 'a.f',
			'p.a > b', '.a i', '.a > .c-d > i', 'p.a + q', '.b ~ q.e',
			'p:is(.a, .b)', 'p:where(.a > .c-d, .a)', 'p:has(> .c-d)', 'p { &.a > b, .c-d i { color: red } }', '.a { & > b, .c-d { color: red } }',
			'p:is(.a) > b:where(:is(.c-d)) > i', 'p:is(:has(.c-d))', 'p:has(> :where(b, .c-d) > i)', '.a { .c-d { i { color: red } } }', 'p { &:has(.c-d) + .e { color: red } }'
		]
	},
	{
		name: 'class-unused',
		req: 'class.css',
		what: 'a class: directive does not make a class selector with another name used: not a prefix, a longer name, a name in another letter case, nor the name of a directive of another element',
		els: [el('p', [attr('class', 'z'), cls('ab', true), cls('x')], el('b', [cls('c', true)])), el('svelte:element', [cls('f', true)])],
		css: [
			'!.a', '!.abc', '!.AB', '!p.c', '!b.ab', '!.ab.c', '!p.c > b', '!.f b', '!.g',
			'p:is(!.c, .ab)', '!p:has(.x)', 'p { !&.c { color: red } }',
			'!.g { !b { color: red } }', 'p:is(!.c, p) > b:where(:is(!.ab, b))', '!p:has(> .ab)', '!p:is(:has(.ab))', '!p:has(:is(.x, .ab))', 'p { b { !.ab { color: red } } }'
		]
	},
	{
		name: 'class-otherwise',
		req: 'class.css',
		what: 'a selector .n that does not match the element otherwise is reported, although the element has class:n',
		els: [el('p', [cls('a', true)], el('b', []))],
		css: ['!b.a', '!.a > p', '!.a + b', '!.a.z', '!.a:is(b)', '!.a#i', '!.a > i']
	},
	{
		name: 'style-used',
		req: 'style.css',
		what: 'an attribute selector on style with any matcher, value and flags is not reported for an element with a style: directive of any property',
		els: [
			el('p', [sty('margin', 'style:margin="0"')], el('b', [])),
			el('q', [attr('style', 'top: 0'), sty('--x', 'style:--x|important={on}')]),
			el('u', [sty('on', 'style:on')]),
			el('svelte:element', [sty('color', 'style:color="red"')])
		],
		css: [
			'[style]', '[STYLE]', 'p[style="z"]', 'p[style*="color"]', "p[style^='z' i]", 'p[style$="z" s]', 'p[style~="z"]', 'p[style|="z"]', 'p[style=""]',
			'q[style="z"]', 'u[style*="z"]', 'a[style*="z"]',
			'p[style*="z"] > b', '[style="z"] + q', 'p:is([style="z"])', 'q:not(.z)[style="z"]', 'p:has(+ [style="z"])', 'p { &[style="z"] { color: red } }', '[style="z"] { & > b { color: red } }',
			'p:is(:has(+ [style="z"]))', '[style="z"] { + [style="y"] { &:not(.z) { color: red } } }'
		]
	},
	{
		name: 'style-unused',
		req: 'style.css',
		what: 'a selector on style is reported if it does not match otherwise, or if the elements that it matches otherwise have no style: directive; the directive provides no attribute of its own name',
		els: [el('p', [sty('color', 'style:color="red"')], el('b', [])), el('q', [attr('style', 'top: 0')])],
		css: ['!b[style]', '!q[style*="color"]', '!p[style].z', '![style="z"] > i', '!p[color]', '!p[styles]', '!p[class]', '!p > b[style*="color"]', 'p:is(!b[style], p)', '!b[style="z"] { !& { color: red } }', '!p:has([style])', '!q:is(:has([style]))']
	}
];

// ---- the model ------------------------------------------------------------------------------------

const cases = CASES.map((c) => {
	const css = `\n${c.css.map((r) => `\t${r}${r.includes('{') ? '' : ' { color: red }'}\n`).join('')}`;
	/** @type {number[]} */
	const marks = [];
	let sheet = '';
	for (const ch of css) {
		if (ch === '!') marks.push(sheet.length);
		else sheet += ch;
	}
	if (c.name.endsWith('-used') ? marks.length : c.css.some((r) => !r.includes('!'))) throw new Error(`${c.name}: wrong marks`);
	nextElement = 0;
	return { ...c, sheet, marks, markup: c.els.map((e) => e.html()).join('\n'), template: c.els.map((e) => e.json()) };
});
/** @type {any[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-unused'], {
		input: JSON.stringify(cases.map((c) => ({ before: '', content: c.sheet, template: c.template, literals: [], runes: true, outside: [] }))),
		encoding: 'utf8'
	})
);

// ---- the tests ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	if (r.syntaxError || !r.distinct || r.errors.length) throw new Error(`${c.name}: not a style sheet of the model: ${JSON.stringify(r)}`);
	if (JSON.stringify(r.warnings) !== JSON.stringify(c.marks)) {
		const at = (/** @type {number[]} */ l) => l.map((i) => JSON.stringify(c.sheet.slice(i, i + 12))).join(' ');
		throw new Error(`${c.name}: the model reports ${at(r.warnings)} and the marks are at ${at(c.marks)}`);
	}
	const script = ["\tconst on = 'x';", "\tconst name = 'u';"].filter((l) => new RegExp(`(class:|style:|[{])${l.split(' ')[1]}\\b`).test(c.markup));
	files.set(`${c.name}/main.svelte`, `${script.length ? `<script>\n${script.join('\n')}\n</script>\n\n` : ''}${c.markup}\n\n<style>${c.sheet}</style>\n`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/14-element-directives-11.js from the Lean model of the unused selectors
// (formal/lean/SvelteStyle/Pkg14ElementDirectives11.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify([c.req, 'css.unused.warning'])},
	description: ${JSON.stringify(c.what[0].toUpperCase() + c.what.slice(1))},
	kind: ${r.warnings.length ? "'compile-warning'" : "'compile'"},
	compileOptions: { runes: true },
	warnings: ${JSON.stringify(Array(r.warnings.length).fill('css_unused_selector'))}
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
