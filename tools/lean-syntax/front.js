/**
 * The Lean front end of the language models (Annex D.4, sec-annex-d-syntax-ast): run
 * `svelte-model ast` on source texts. The JavaScript oracle of the model is computed here:
 *
 * - the answers of the external nonterminals at the positions where Match tries them, recorded
 *   while grammar/peg.js matches the source text with the external nonterminals of
 *   grammar/externals.js (as grammar/lean-differential.js does), for [TS] and, for a source text
 *   that the grammar does not match with [TS] false, for [TS] true (notation.syntax-error.ts-retry);
 * - the answers that the model reads besides those (`addAnswers`): `@UnicodeIDStart` and
 *   `@UnicodeIDContinue` at the code points that are not ASCII, and the answers for [TS] false where the match with [TS]
 *   true tried an external nonterminal;
 * - [TS], IsTypeScriptSource of grammar/externals.js (an ECMAScript regular expression);
 * - optionally, the facts of the program fragments (`fragments`, for the top-level statements of
 *   the scripts), which the caller supplies.
 *
 * The named character reference table of the HTML standard is data, passed to the model as
 * `namedReferences` (one code point) and `namedReferencesTwo` (two code points). The names are
 * read from the copy that the svelte package ships (`entities.js`), and the replacements from the
 * HTML parser of jsdom, because that copy holds only the first of two code points
 * (sec-annex-f-charref-two).
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { JSDOM } from 'jsdom';
import { extractGrammar } from '../../grammar/extract.js';
import { externals, preprocess } from '../../grammar/externals.js';
import { compileGrammar } from '../../grammar/peg.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
/** The executable; `SVELTE_MODEL_BIN` names another build (for example one in a clone of formal/lean). */
export const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));

/** External nonterminal name -> JSON form of `SvelteCore.External`. */
const leanExternal = (/** @type {string} */ name) => name[0].toLowerCase() + name.slice(1);

/** @type {Array<{ name: string, start: number, end: number }>} */
let recorded = [];
const recording = Object.fromEntries(
	Object.entries(externals).map(([name, ext]) => [
		name,
		{
			...ext,
			match: (/** @type {any} */ ctx, /** @type {number} */ index) => {
				const end = ext.match(ctx, index);
				recorded.push({ name, start: index, end });
				return end;
			}
		}
	])
);
const { productions, errors } = extractGrammar(path.join(ROOT, 'spec'));
if (errors.length) throw new Error(errors.map((e) => e.message).join('\n'));
const grammar = compileGrammar(productions, recording);

/**
 * The named character reference table (sec-decodecharacterreferences): the names whose replacement
 * has one code point, as [name, code point], and those whose replacement has two, as
 * [name, [first, second]].
 */
export async function namedReferences() {
	const file = path.join(ROOT, 'node_modules/svelte/src/compiler/phases/1-parse/utils/entities.js');
	const table = (await import(pathToFileURL(file).href)).default;
	const names = Object.keys(table);
	const cells = JSDOM.fragment(names.map((n) => `<p>&${n}</p>`).join('')).children;
	/** @type {Array<[string, number]>} */
	const one = [];
	/** @type {Array<[string, [number, number]]>} */
	const two = [];
	for (const [i, name] of names.entries()) {
		const cps = Array.from(/** @type {string} */ (cells[i].textContent), (c) => /** @type {number} */ (c.codePointAt(0)));
		if (cps[0] !== table[name] || cps.length > 2) throw new Error(`named character reference ${name}: ${cps} in the HTML parser, ${table[name]} in entities.js`);
		if (cps.length === 1) one.push([name, cps[0]]);
		else two.push([name, [cps[0], cps[1]]]);
	}
	return { one, two };
}

/**
 * The answers recorded while peg.js matches `text`, in code point offsets.
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 * @param {boolean} lfOnly
 */
function answers(text, ts, lfOnly) {
	recorded = [];
	const result = grammar.parse(text, 'Component', { ts, lfOnly });
	const u16ToCp = new Map();
	for (let cp = 0; cp < result.cpToU16.length; cp++) u16ToCp.set(result.cpToU16[cp], cp);
	const seen = new Set();
	/** @type {Array<{ external: string, start: number, stop: number | null }>} */
	const table = [];
	/** @type {Array<{ name: string, start: number, end: number }>} */
	const raw = [];
	for (const r of recorded) {
		const key = `${r.name}:${r.start}`;
		if (seen.has(key)) continue;
		seen.add(key);
		const start = u16ToCp.get(r.start);
		if (start === undefined) continue;
		raw.push(r);
		table.push({ external: leanExternal(r.name), start, stop: r.end >= 0 ? (u16ToCp.get(r.end) ?? null) : null });
	}
	return { ok: result.ok, table, raw, seen, u16ToCp, cpToU16: result.cpToU16 };
}

/**
 * Add to `main` (the answers for [TS] false) the answers of the external nonterminals that the
 * model reads besides those that Match tries:
 * - `@UnicodeIDStart` and `@UnicodeIDContinue` at every code point that is not ASCII
 *   (decl.invalid-type: whether the word `var`, `interface` or `enum` is followed by an
 *   IdentifierPart; sec-externalpattern step 1: whether an identifier begins a pattern);
 * - for a source text that is not matched, the answers for [TS] false at the positions where the
 *   match with [TS] true tried an external nonterminal, and, for `@SnippetParameters` with [TS]
 *   true that begins with `<`, at each `(` of its match (notation.syntax-error.ts-retry: whether
 *   a match with [TS] true contains TypeScript syntax, `Errors.containsTs`).
 * @param {string} text
 * @param {boolean} ts
 * @param {boolean} lfOnly
 * @param {ReturnType<typeof answers>} main
 * @param {ReturnType<typeof answers> | null} other the answers for [TS] true
 */
function addAnswers(text, ts, lfOnly, main, other) {
	/** @param {string} name @param {number} u16 */
	const add = (name, u16) => {
		const key = `${name}:${u16}`;
		const start = main.u16ToCp.get(u16);
		if (main.seen.has(key) || start === undefined) return;
		main.seen.add(key);
		const ctx = { source: text, ts, lfOnly, error: null };
		const end = externals[name].match(ctx, u16);
		main.table.push({ external: leanExternal(name), start, stop: end >= 0 ? (main.u16ToCp.get(end) ?? null) : null });
	};
	for (let cp = 0; cp < main.cpToU16.length; cp++) {
		const u16 = main.cpToU16[cp];
		if (u16 < text.length && /** @type {number} */ (text.codePointAt(u16)) >= 128) {
			add('UnicodeIDStart', u16);
			add('UnicodeIDContinue', u16);
		}
	}
	if (!other) return;
	for (const r of other.raw) {
		add(r.name, r.start);
		if (r.name === 'SnippetParameters' && r.end >= 0 && text[r.start] === '<') {
			for (let k = r.start; k < r.end; k++) if (text[k] === '(') add('SnippetParameters', k);
		}
	}
}

/**
 * The input item of `svelte-model ast` for a source text (before preprocessing).
 * @param {string} source
 * @param {{ fragments?: any[] }} [extra]
 */
export function astItem(source, extra = {}) {
	const pre = preprocess(source);
	const main = answers(pre.text, pre.ts, pre.lfOnly);
	const other = !main.ok && !pre.ts ? answers(pre.text, true, pre.lfOnly) : null;
	addAnswers(pre.text, pre.ts, pre.lfOnly, main, other);
	const item = { ts: pre.ts, externals: main.table, fragments: extra.fragments ?? [] };
	if (other) item.externalsTs = other.table;
	if (source.isWellFormed()) item.source = source;
	else item.units = Array.from({ length: source.length }, (_, i) => source.charCodeAt(i));
	return item;
}

/** How to run `ast`: the executable when it provides the command, and otherwise the runner
 *  tools/lean-syntax/run.lean through `lake env lean --run` (same input and output). */
export function astCommand() {
	if (process.env.SVELTE_MODEL_BIN) return { cmd: BIN, args: ['ast'], cwd: ROOT, how: `${BIN} ast` };
	// the executable only when it is newer than every source file of SvelteSyntax
	const srcDir = path.join(ROOT, 'formal/lean/SvelteSyntax');
	const newest = Math.max(...fs.readdirSync(srcDir).map((f) => fs.statSync(path.join(srcDir, f)).mtimeMs));
	if (fs.existsSync(BIN) && fs.statSync(BIN).mtimeMs > newest) {
		try {
			const cmds = JSON.parse(execFileSync(BIN, ['commands'], { encoding: 'utf8' }));
			if (cmds.some((c) => c.name === 'ast' && c.implemented)) return { cmd: BIN, args: ['ast'], cwd: ROOT, how: 'svelte-model ast' };
		} catch {}
	}
	const elan = path.join(ROOT, '.tools/elan');
	const env = { ...process.env };
	let lake = 'lake';
	if (fs.existsSync(path.join(elan, 'bin/lake'))) {
		lake = path.join(elan, 'bin/lake');
		env.ELAN_HOME = elan;
		env.PATH = `${path.join(elan, 'bin')}:${env.PATH}`;
	}
	return {
		cmd: lake,
		args: ['env', 'lean', '--run', path.join(ROOT, 'tools/lean-syntax/run.lean'), 'ast'],
		cwd: path.join(ROOT, 'formal/lean'),
		env,
		how: 'lake env lean --run tools/lean-syntax/run.lean ast'
	};
}

/**
 * Run `svelte-model ast` on items.
 * @param {any[]} items
 * @returns {Promise<any[]>}
 */
export async function runAst(items, { batch = 200, command = astCommand() } = {}) {
	const refs = await namedReferences();
	const out = [];
	for (let k = 0; k < items.length; k += batch) {
		const chunk = items.slice(k, k + batch);
		const res = await new Promise((resolve, reject) => {
			const child = spawn(command.cmd, command.args, { stdio: ['pipe', 'pipe', 'pipe'], cwd: command.cwd, env: command.env ?? process.env });
			const bufs = [];
			const errs = [];
			child.stdout.on('data', (d) => bufs.push(d));
			child.stderr.on('data', (d) => errs.push(d));
			child.on('error', reject);
			child.on('close', (code) => {
				const text = Buffer.concat(bufs).toString('utf8');
				try {
					const json = JSON.parse(text);
					if (code === 0 && Array.isArray(json)) resolve(json);
					else reject(new Error(json?.error ?? `exit ${code}`));
				} catch {
					reject(new Error(`exit ${code}: ${Buffer.concat(errs).toString('utf8').slice(0, 500) || text.slice(0, 500)}`));
				}
			});
			child.stdin.end(JSON.stringify({ namedReferences: refs.one, namedReferencesTwo: refs.two, items: chunk }));
		});
		out.push(...res);
	}
	return out;
}
