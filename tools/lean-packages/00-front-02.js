#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-02) for identifiers
 * (sec-identifier) from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg00Front02*.lean, Annex D.4).
 *
 * `svelte-model identifier` runs Match of `Identifier` on every name below and says whether it is an
 * identifier (theorem `accepts_iff`); it also gives the words of the production
 * `IdentifierReservedWord`. The properties `ID_Start` and `ID_Continue` of the code points outside
 * ASCII are data, read from the regular expressions of the host.
 *
 * - accepted names: runtime tests that use the name as the name of a snippet, the index of an each
 *   block, an identifier pattern and a shorthand attribute. `ast` accepts the component; the expected
 *   HTML is that of `render` for the component in which the names are replaced with n0, n1, ...,
 *   because the expressions of `render` have ASCII names only and a bound name is not observable.
 *   The name of a shorthand attribute is observable: it is put back into the HTML (these names are
 *   in ASCII lower case, and none of them is an attribute that HTML gives a meaning);
 * - sequences that are not identifiers: compile-error tests with the code of `ast`.
 *
 *   node tools/lean-packages/00-front-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-00-front-02');
const check = process.argv.includes('--check');

/** @param {string} command @param {any} input */
const model = (command, input) =>
	JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/**
 * What the model says about names: `accepted` (the whole text is an identifier) and `stop` (the end
 * of the match of `Identifier` at its start, or null).
 * @param {string[]} names
 * @returns {{ words: string[], names: Array<{ accepted: boolean, stop: number | null }> }}
 */
function identifiers(names) {
	const others = [...new Set(names.flatMap((n) => Array.from(n, (c) => /** @type {number} */ (c.codePointAt(0)))))].filter((c) => c >= 128);
	const having = (/** @type {RegExp} */ re) => others.filter((c) => re.test(String.fromCodePoint(c)));
	const out = model('identifier', {
		names: names.map((n) => Array.from({ length: n.length }, (_, i) => n.charCodeAt(i))),
		idStart: having(/^\p{ID_Start}$/u),
		idContinue: having(/^\p{ID_Continue}$/u)
	});
	return { words: out.words.map((/** @type {number[]} */ w) => String.fromCodePoint(...w)), names: out.names };
}

const WORDS = identifiers([]).words;

const R = (/** @type {string} */ id) => `notation.identifier.${id}`;

/** Where a name is used: the snippet name, the index, the pattern and the shorthand attribute. */
const USES = {
	snippet: (/** @type {string} */ n) => `{#snippet ${n}()}<b>s</b>{/snippet}{@render ${n}()}`,
	// not {name}: sec-annex-f-decl-keyword is about an expression tag that begins with `var$`
	index: (/** @type {string} */ n) => `{#each xs as x, ${n}}<i>{x + ${n}}</i>{/each}`,
	pattern: (/** @type {string} */ n) => `{#each xs as ${n}}<u>{${n}}</u>{/each}`,
	shorthand: (/** @type {string} */ n) => `{#each xs as ${n}}<p {${n}}></p>{/each}`
};
/** @typedef {keyof typeof USES} Use */

/** The error cases: the name where a component needs an identifier. */
const ERRORS = {
	index: { source: (/** @type {string} */ n) => `{#each ['a'] as x, ${n}}{x}{/each}\n`, where: 'as the index of an each block' },
	snippet: { source: (/** @type {string} */ n) => `{#snippet ${n}()}a{/snippet}\n`, where: 'as the name of a snippet' },
	shorthand: { source: (/** @type {string} */ n) => `<p {${n}}>a</p>\n`, where: 'as a shorthand attribute' },
	pattern: { source: (/** @type {string} */ n) => `{#each ['a'] as ${n}}a{/each}\n`, where: 'as an identifier pattern' }
};
/** @typedef {keyof typeof ERRORS} Position */

const label = (/** @type {string} */ c) => `U+${/** @type {number} */ (c.codePointAt(0)).toString(16).toUpperCase().padStart(4, '0')}`;
const slug = (/** @type {string} */ c) => /** @type {number} */ (c.codePointAt(0)).toString(16).padStart(4, '0');

/** @type {Array<{ name: string, spec: string[], description: string, names: string[], uses: Use[] }>} */
const ACCEPT = [
	{ name: 'start-ascii', spec: [R('start')], description: 'Every ASCII letter and _ is an identifier', names: [...'abcdefghijklmnopqrstuvwyzABCDEFGHIJKLMNOPQRSTUVWXYZ_'], uses: ['index'] },
	...['ñ', 'ª', 'Ω', 'ж', '名', 'ひ', 'ך', 'Ⅷ', '℘', '゛'].map((c) => ({
		name: `start-${slug(c)}`,
		spec: [R('start')],
		description: `An identifier starts with ${label(c)}, which has the property ID_Start`,
		names: [c, `${c}1`],
		uses: /** @type {Use[]} */ (['snippet', 'index', 'pattern'])
	})),
	{ name: 'start-low-line', spec: [R('start')], description: 'An identifier starts with _', names: ['_', '_1', '__a'], uses: ['snippet', 'index', 'pattern', 'shorthand'] },
	{ name: 'start-dollar', spec: [R('start')], description: 'An identifier starts with $', names: ['$a', '$1'], uses: ['index'] },
	{ name: 'part-ascii', spec: [R('part')], description: 'ASCII letters, digits, _ and $ continue an identifier', names: [...'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_$'].map((c) => `q${c}q`), uses: ['index'] },
	...['·', '\u0301', '‿', '٣', '〮', '\u200c', '\u200d'].map((c) => ({
		name: `part-${slug(c)}`,
		spec: [R('part')],
		description: `${label(c)} continues an identifier`,
		names: [`a${c}`, `a${c}b`],
		uses: /** @type {Use[]} */ (['snippet', 'index', 'pattern'])
	})),
	...['𝑥', '𠮷', '𐐨'].map((c) => ({
		name: `supplementary-start-${slug(c)}`,
		spec: [R('supplementary'), R('start')],
		description: `${label(c)}, outside the Basic Multilingual Plane, starts an identifier`,
		names: [c, `${c}a`],
		uses: /** @type {Use[]} */ (['snippet', 'index', 'pattern'])
	})),
	...['𝑥', '𠮷', '𝟘', '\u{E0100}'].map((c) => ({
		name: `supplementary-part-${slug(c)}`,
		spec: [R('supplementary'), R('part')],
		description: `${label(c)}, outside the Basic Multilingual Plane, continues an identifier`,
		names: [`a${c}`, `a${c}b`],
		uses: /** @type {Use[]} */ (['snippet', 'index', 'pattern'])
	})),
	...[['letter', 'x'], ['digit', '0'], ['low-line', '_'], ['dollar', '$'], ['joiner', '\u200d'], ['supplementary', '𝑥']].map(([n, suffix]) => ({
		name: `prefix-${n}`,
		spec: [R('reserved-prefix')],
		description: `Every template reserved word followed by ${label(suffix)} is an identifier`,
		names: WORDS.map((w) => w + suffix),
		uses: /** @type {Use[]} */ (n === 'letter' ? ['snippet', 'index', 'pattern', 'shorthand'] : ['index'])
	})),
	{ name: 'prefix-named', spec: [R('reserved-prefix')], description: 'inx, iffy and classes are identifiers', names: ['inx', 'iffy', 'classes'], uses: ['snippet', 'index', 'pattern', 'shorthand'] },
	{ name: 'prefix-reserved-words', spec: [R('reserved-prefix')], description: 'A template reserved word followed by another one is an identifier', names: WORDS.map((w, i) => w + WORDS[(i + 7) % WORDS.length]), uses: ['index', 'pattern'] },
	...['as', 'async', 'from', 'get', 'of', 'set', 'undefined', 'NaN', 'Infinity'].map((n) => ({
		name: `contextual-${n.toLowerCase()}`,
		spec: [R('contextual')],
		description: `${n} is an identifier`,
		names: [n],
		// async is a boolean attribute
		uses: /** @type {Use[]} */ (/^[a-z]+$/.test(n) && n !== 'async' ? ['snippet', 'index', 'pattern', 'shorthand'] : ['snippet', 'index', 'pattern'])
	})),
	{ name: 'case-first', spec: [R('case-sensitive')], description: 'Every template reserved word with an upper case first letter is an identifier', names: WORDS.map((w) => w[0].toUpperCase() + w.slice(1)), uses: ['snippet', 'index', 'pattern'] },
	{ name: 'case-last', spec: [R('case-sensitive')], description: 'Every template reserved word with an upper case last letter is an identifier', names: WORDS.map((w) => w.slice(0, -1) + /** @type {string} */ (w.at(-1)).toUpperCase()), uses: ['index', 'pattern'] },
	{ name: 'case-all', spec: [R('case-sensitive')], description: 'Every template reserved word in upper case is an identifier', names: WORDS.map((w) => w.toUpperCase()), uses: ['snippet', 'index', 'pattern'] },
	{ name: 'case-named', spec: [R('case-sensitive')], description: 'If, NULL and True are identifiers', names: ['If', 'NULL', 'True'], uses: ['snippet', 'index', 'pattern'] }
];

/** @type {Position[]} */
const ALL = ['index', 'snippet', 'shorthand', 'pattern'];

/** @type {Array<{ name: string, spec: string[], text: string, at: Position, what: string }>} */
const REJECT = [
	...WORDS.flatMap((w) =>
		// every word at every position: a reader of its own at one of them could have another list
		ALL.map((at) => ({
			name: `reserved-${w}-${at}`,
			spec: [R('reserved')],
			text: w,
			at,
			what: `The template reserved word ${w}`
		}))
	),
	...['1', '-', '\u0301', '·', '‿', '\u200c', '\u200d', '\u200b', '€', '٣'].map((c) => ({
		name: `not-start-${slug(c)}`,
		spec: [R('start')],
		text: `${c}a`,
		at: /** @type {Position} */ ('index'),
		what: `A name that starts with ${label(c)}, which is neither ID_Start nor $ or _,`
	})),
	...['-', '€', '\u200b', '\u2060', '\u00ad', '#'].map((c) => ({
		name: `not-part-${slug(c)}`,
		spec: [R('part')],
		text: `a${c}b`,
		at: /** @type {Position} */ ('index'),
		what: `A name with ${label(c)}, which is neither ID_Continue nor $, U+200C or U+200D,`
	})),
	...['😀', '\u{E0100}', '𝟘'].map((c) => ({
		name: `supplementary-not-start-${slug(c)}`,
		spec: [R('supplementary'), R('start')],
		text: `${c}a`,
		at: /** @type {Position} */ ('index'),
		what: `A name that starts with ${label(c)}, which does not have the property ID_Start,`
	})),
	...[['four-digits', '\\u0061'], ['braces', '\\u{61}'], ['four-digits-after', 'a\\u0062'], ['braces-after', 'a\\u{62}']].flatMap(([n, text]) =>
		ALL.map((at) => ({ name: `escape-${n}-${at}`, spec: [R('no-escapes')], text, at, what: `The Unicode escape sequence of ${text}` }))
	),
	{ name: 'escape-reserved', spec: [R('no-escapes')], text: 'i\\u006e', at: 'index', what: 'The Unicode escape sequence of i\\u006e' }
];

// the model decides which names are identifiers
const acceptNames = ACCEPT.flatMap((c) => c.names);
for (const [i, o] of identifiers(acceptNames).names.entries())
	if (!o.accepted) throw new Error(`the model does not accept ${JSON.stringify(acceptNames[i])}`);
for (const [i, o] of identifiers(REJECT.map((c) => c.text)).names.entries())
	if (o.accepted) throw new Error(`the model accepts ${JSON.stringify(REJECT[i].text)}`);

/** @param {string[]} names @param {Use[]} uses */
const accepted = (names, uses) =>
	`<script>\n\tlet xs = ['a', 'b'];\n</script>\n\n${names.map((n) => uses.map((u) => USES[u](n)).join('')).join('\n')}\n`;

const CASES = [
	...ACCEPT.map((c) => ({
		name: c.name,
		spec: c.spec,
		description: c.description,
		source: accepted(c.names, c.uses),
		renamed: accepted(c.names.map((_, i) => `n${i}`), c.uses),
		names: c.names,
		accept: true
	})),
	...REJECT.map((c) => ({ name: c.name, spec: c.spec, description: `${c.what} is not accepted ${ERRORS[c.at].where}`, source: ERRORS[c.at].source(c.text), renamed: '', names: [], accept: false }))
];

/**
 * The fragment of `ast` as `render` reads it: the parameters of a snippet are the text between the
 * parentheses, which `ast` includes (@SnippetParameters matches them).
 * @param {any} value
 * @returns {any}
 */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const text = out.snippetBlock?.b.parameters.text;
	if (text !== undefined) {
		if (!/^\(.*\)$/s.test(text)) throw new Error(`snippet parameters: ${text}`);
		out.snippetBlock.b.parameters.text = text.slice(1, -1);
	}
	return out;
}

const run = (/** @type {string[]} */ sources) => runAst(sources.map((s) => astItem(s)), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });
const outs = await run(CASES.map((c) => c.source));
const renamed = await run(CASES.map((c) => c.renamed));

const header = `// Generated by tools/lean-packages/00-front-02.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front02.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of CASES.entries()) {
	const o = outs[i];
	if (o.ok !== c.accept) throw new Error(`${c.name}: the model ${o.ok ? 'accepts' : `rejects (${o.error?.code})`} the source text`);
	let expect;
	if (c.accept) {
		const r = model('render', { main: 'Main', components: [{ name: 'Main', props: [], fragment: forRender(renamed[i].component.fragment) }], steps: [[['xs', "['a', 'b']"]]] });
		const html = r.steps?.[0]?.html;
		if (typeof html !== 'string') throw new Error(`${c.name}: ${JSON.stringify(r)}`);
		// the names of the shorthand attributes
		const named = html.replace(/<p n(\d+)=/g, (_, k) => `<p ${c.names[k]}=`);
		expect = `kind: 'runtime',\n\tcompileOptions: { runes: true },\n\thtml: ${JSON.stringify(named)}`;
	} else {
		expect = `kind: 'compile-error',\n\tcompileOptions: { runes: true },\n\terror: { code: ${JSON.stringify(o.error.code)} }`;
	}
	if (files.has(`${c.name}/test.js`)) throw new Error(`two cases are named ${c.name}`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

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
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
