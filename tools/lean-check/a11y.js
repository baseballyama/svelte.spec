/**
 * The accessibility diagnostics of the Lean model (formal/lean/SvelteStatic/A11y.lean,
 * `svelte-model a11y`) in the differential test (tools/lean-check-diff.js) and in the generated
 * tests (tools/gen-lean-a11y-tests.js). See spec/93-annex-d-formal/05-static.md
 * (sec-annex-d-static-a11y).
 *
 * `a11yExtras` computes the two inputs of `a11y` that `check` does not have: the value of the
 * `experimental.customRenderer` compile option (`RendererOption`), and the answers of the oracle
 * `JsText` (`TextTable`) for the strings of the component: `String.prototype.toLowerCase`,
 * ToNumber, `String.prototype.trim`, `String.prototype.split` with `/\s+/`, and the tests of
 * `/^\W*javascript:/i` and `/\b(image|picture|photo)\b/i`, for every attribute name, every text
 * of an attribute value and every text node, and for the trimmed and lowercased forms of these.
 * These are ECMAScript's, computed by the JavaScript engine that runs this file.
 *
 * `a11yPass` runs `a11y` on the inputs of the differential test and compares, for every
 * `compile-warning` test and every `compile` test with a warning list, the multiset of the
 * `a11y_*` codes of the model with the expected ones.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { convert } from './convert.js';
import { callOption } from './codes.js';
import { astItem, runAst, astCommand } from '../lean-syntax/front.js';

/** The class of ToNumber(s) (`NumClass`). */
export function numClass(s) {
	const n = Number(s);
	if (Number.isNaN(n)) return 'nan';
	return { number: { integral: Number.isInteger(n), sign: n > 0 ? 'pos' : n < 0 ? 'neg' : 'zero' } };
}

/** ASCII lowercase, the fallback of `TextTable.toJsText`. */
const asciiLower = (s) => s.replace(/[A-Z]/g, (c) => c.toLowerCase());

/** The strings of a component JSON value that the rules lowercase or convert. */
function strings(v, out = new Set()) {
	if (Array.isArray(v)) v.forEach((x) => strings(x, out));
	else if (v && typeof v === 'object') {
		// an attribute (SvelteCore.Attribute)
		if (typeof v.name === 'string' && v.nameSpan && 'value' in v) out.add(v.name);
		// a text chunk of an attribute value (SvelteCore.Chunk.text)
		if (v.text && typeof v.text.data === 'string' && typeof v.text.raw === 'string') {
			out.add(v.text.data);
			out.add(v.text.data.trim());
		}
		// a text node (SvelteCore.Node.text)
		if (v.text && v.text.t && typeof v.text.t.data === 'string' && typeof v.text.t.raw === 'string') {
			out.add(v.text.t.data);
		}
		Object.values(v).forEach((x) => strings(x, out));
	}
	return out;
}

/** The `TextTable` of a component (only the entries that differ from the fallback). */
export function textTable(component) {
	const lower = [];
	const numbers = [];
	const trims = [];
	const splits = [];
	const javascriptUrls = [];
	const redundantAlts = [];
	const all = new Set();
	for (const s of strings(component)) {
		all.add(s);
		all.add(s.toLowerCase());
		all.add(s.trim().toLowerCase());
	}
	for (const s of all) {
		const l = s.toLowerCase();
		if (l !== asciiLower(s)) lower.push([s, l]);
		const n = numClass(s);
		if (n !== 'nan') numbers.push([s, n]);
		const t = s.trim();
		if (t !== s) trims.push([s, t]);
		const parts = s.split(/\s+/);
		if (parts.length !== 1 || parts[0] !== s) splits.push([s, parts]);
		if (/^\W*javascript:/i.test(s)) javascriptUrls.push(s);
		if (/\b(image|picture|photo)\b/i.test(s)) redundantAlts.push(s);
	}
	return { lower, numbers, trims, splits, javascriptUrls, redundantAlts };
}

/** The `RendererOption` of compile options (sec-componentrenderermodule steps 1-6). */
export function rendererOption(co = {}, filename = co.filename ?? 'main.svelte') {
	const o = co.experimental?.customRenderer;
	if (o === undefined) return 'unset';
	if (o === true) return 'true_';
	if (typeof o === 'string') return { module: { s: o } };
	if (typeof o === 'function') {
		const r = callOption(o, filename);
		return { function: { result: typeof r === 'string' ? r : null } };
	}
	return 'unset';
}

/** The 42 codes of sec-a11y-diagnostics (`A11yCode`), read from formal/lean/SvelteStatic/A11y.lean. */
export function a11yCodes(leanDir) {
	const src = fs.readFileSync(path.join(leanDir, 'SvelteStatic/A11y.lean'), 'utf8');
	const body = src.slice(src.indexOf('inductive A11yCode where'), src.indexOf('deriving', src.indexOf('inductive A11yCode where')));
	return [...body.matchAll(/\|\s*(a11y_[a-z_]*)/g)].map((m) => m[1]);
}

/**
 * The codes for which the `warningFilter` compile option returns false (a11y.warning-filter),
 * asked of the function with a warning object that has only a code (the message and the position
 * are implementation-defined).
 */
export function filteredCodes(co, codes) {
	if (typeof co.warningFilter !== 'function') return [];
	return codes.filter((code) => !co.warningFilter({ code, message: '', filename: co.filename }));
}

/** Whether `<svelte:options>` of a component has a `customRenderer` attribute. */
function rendererAttribute(component) {
	return (component.options ?? []).some((e) => e.attributes.some((a) => a.attribute?.a.name === 'customRenderer'));
}

/**
 * The extra fields of the input of `a11y` for a component and compile options. The function of
 * `experimental.customRenderer` is not called for a component with a `customRenderer` attribute
 * (options.compile.custom-renderer-function); the model does not read its result then
 * (`rendererModule`), and the input has null.
 */
export function a11yExtras(component, co = {}, codes = [], filename = undefined) {
	const skipped = typeof co.experimental?.customRenderer === 'function' && rendererAttribute(component);
	return { renderer: skipped ? { function: { result: null } } : rendererOption(co, filename), text: textTable(component), filtered: filteredCodes(co, codes) };
}

/**
 * The tests with expected compile warnings that the differential test leaves out (`skip`, the
 * paths of its rows) and whose accessibility warnings are still those of `main.svelte` alone:
 * tests with other component files (a compile test compiles `main.svelte` only), with the
 * options `experimental.customRenderer` or `warningFilter`, of the reference level, and runtime
 * tests whose only component file is `main.svelte`. The abstract syntax is the Lean front end's
 * (`svelte-model ast`); the JavaScript facts are those of convert.js for the reference parser's
 * tree, without re-keying, or none if the converter fails.
 */
export async function a11yExtraRows(suite, skip, filter) {
	const dirs = [];
	const walk = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walk(p);
			else if (e.name === 'test.js') dirs.push(path.dirname(p));
		}
	};
	walk(suite);
	const rows = [];
	for (const dir of dirs.sort()) {
		const rel = path.relative(suite, dir);
		if (skip.has(rel) || (filter && !rel.includes(filter))) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		if (!/warnings\s*:/.test(src)) continue;
		const t = (await import(pathToFileURL(path.join(dir, 'test.js')))).default;
		if (t.warnings === undefined || !fs.existsSync(path.join(dir, 'main.svelte'))) continue;
		const comps = fs.readdirSync(dir, { recursive: true }).map(String).filter((f) => f.endsWith('.svelte') || /\.svelte\.(js|ts)$/.test(f));
		const compileKind = t.kind === 'compile' || t.kind === 'compile-warning';
		if (!compileKind && !(t.kind === 'runtime' || t.kind === 'ssr')) continue;
		if (!compileKind && comps.length !== 1) continue;
		const co = t.compileOptions ?? {};
		if (typeof co.runes === 'function' || typeof co.customElement === 'function') continue;
		const source = fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8');
		let conv = null;
		try {
			conv = convert(source, co);
		} catch {}
		rows.push({ rel, kind: compileKind ? t.kind : 'compile-warning', expectedWarnings: t.warnings, source, co, conv });
	}
	const ins = await a11yInputs(rows);
	return rows.flatMap((r, i) => (ins[i] ? [{ rel: r.rel, kind: r.kind, expectedWarnings: r.expectedWarnings, co: r.co, input: ins[i] }] : []));
}

/**
 * The inputs of `check` (without the extra fields of `a11y`) for source texts with compile
 * options, `{ source, co, conv? }`: the abstract syntax of the Lean front end (`svelte-model
 * ast`), and the JavaScript facts of convert.js (`conv`, computed when not given), or none. null
 * for a source text that the Lean grammar rejects.
 */
export async function a11yInputs(items) {
	const convs = items.map((r) => {
		if (r.conv !== undefined) return r.conv;
		try {
			return convert(r.source, r.co ?? {});
		} catch {
			return null;
		}
	});
	const outs = await runAst(items.map((r, i) => astItem(r.source, { fragments: convs[i]?.syntax.fragments ?? [] })), { command: astCommand() });
	return items.map((r, i) => {
		const o = outs[i];
		if (!o.ok) return null;
		const co = r.co ?? {};
		const base = convs[i] ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] } };
		const options = { runes: co.runes ?? null, customElement: !!co.customElement, experimentalAsync: !!co.experimental?.async };
		return { component: o.component, syntax: base.syntax, static: base.static, options };
	});
}

/** Whether the executable provides `a11y`. */
export function hasA11y(exe) {
	try {
		const r = spawnSync(exe, ['commands'], { encoding: 'utf8' });
		return JSON.parse(r.stdout).some((c) => c.name === 'a11y' && c.implemented);
	} catch {
		return false;
	}
}

/** Runs `svelte-model a11y` on a list of inputs. */
export function runA11y(exe, inputs, cwd) {
	const res = spawnSync(exe, ['a11y'], { cwd, input: JSON.stringify(inputs), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`svelte-model a11y failed: ${res.stdout?.slice(0, 2000)} ${res.stderr?.slice(0, 2000)}`);
	return JSON.parse(res.stdout);
}

/**
 * The comparison of the accessibility warnings over the rows of the differential test: each row
 * `{ rel, kind, expectedWarnings, input, co }`.
 */
export async function a11yPass(rows, exe, cwd, { verbose = false, suite, filter } = {}) {
	const isA11y = (c) => c.startsWith('a11y_');
	const codes = a11yCodes(cwd);
	const extra = suite ? await a11yExtraRows(suite, new Set(rows.map((r) => r.rel)), filter) : [];
	const compared = [...rows, ...extra].filter((r) => r.input && (r.kind === 'compile-warning' || (r.kind === 'compile' && r.expectedWarnings !== undefined)));
	const inputs = compared.map((r) => ({ ...r.input, ...a11yExtras(r.input.component, r.co, codes, suite && path.join(suite, r.rel, 'main.svelte')) }));
	const t0 = Date.now();
	const outs = inputs.length ? runA11y(exe, inputs, cwd) : [];
	const seconds = ((Date.now() - t0) / 1000).toFixed(1);
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const perCode = {};
	compared.forEach((r, i) => {
		const o = outs[i];
		if (o.error) {
			inc('model input error');
			disagreements.push({ test: r.rel, why: 'model input error', detail: o.error });
			return;
		}
		const exp = (r.expectedWarnings ?? []).filter(isA11y).sort();
		const got = o.warnings.map((w) => w.code).sort();
		const withA11y = exp.length > 0 || got.length > 0;
		if (exp.join() === got.join()) {
			inc(withA11y ? 'a11y warnings agree' : 'no a11y warnings (agree)');
			for (const c of exp) (perCode[c] ??= { agree: 0, disagree: 0 }).agree++;
		} else {
			inc('a11y warnings differ');
			for (const c of new Set([...exp, ...got])) {
				const k = exp.filter((x) => x === c).length === got.filter((x) => x === c).length ? 'agree' : 'disagree';
				(perCode[c] ??= { agree: 0, disagree: 0 })[k]++;
			}
			disagreements.push({ test: r.rel, expected: exp, model: got, rules: o.warnings.map((w) => w.rule) });
		}
	});
	console.log(`accessibility warnings (svelte-model a11y, ${seconds}s): ${compared.length} tests compared (${extra.length} of them outside the subset of check)`);
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	const testsWithA11y = compared.filter((r, i) => (r.expectedWarnings ?? []).some(isA11y)).length;
	console.log(`  tests that expect an a11y warning: ${testsWithA11y}; codes expected: ${Object.keys(perCode).length}`);
	if (verbose) {
		console.log('a11y per code:');
		for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
	}
	if (verbose || disagreements.length) {
		console.log('a11y disagreements:');
		for (const d of disagreements) console.log('  ' + JSON.stringify(d));
	}
	return { stats, disagreements, compared: compared.length };
}
