/**
 * Differential test of the Lean static semantics (formal/lean/SvelteStatic, `svelte-model check`)
 * against the conformance suite: for every `compile-error` and `compile-warning` test (and, as a
 * control, every `compile` test) whose source is within the formalized subset, compares the
 * diagnostic codes of the model with those the test expects, restricted to the codes the model
 * decides. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-differential).
 *
 *   node tools/lean-check-diff.js [--front lean|svelte] [--filter substring] [--json out.json] [--verbose] [--strict]
 *
 * Front end (`--front lean`, the default): the abstract syntax is the one that the Lean model
 * constructs from its own parse of the source text (formal/lean/SvelteSyntax, `svelte-model ast`,
 * tools/lean-syntax/front.js): preprocessing, the grammar of the specification and the
 * construction of sec-grammar-notation-abstract-syntax. A source text that the Lean grammar
 * rejects is a syntax error of the model, whose code (SvelteSyntax/Errors.lean) is compared with
 * the expected one. Only the answers of the JavaScript oracles (the facts of the JavaScript
 * fragments, JsSyntax and JsStatic) still come from `svelte/compiler` `parse` through
 * tools/lean-check/convert.js; they are re-keyed to the fragments of the Lean abstract syntax
 * (`rekey`). `--front svelte` builds the abstract syntax from `svelte/compiler` `parse` by
 * tools/lean-check/convert.js, as before. The model runs as
 * `formal/lean/.lake/build/bin/svelte-model check` when that executable provides `check`, and
 * otherwise through `lake env lean --run tools/lean-check/run.lean` (same input and output).
 *
 * The formalized subset: a test whose only component or module file is `main.svelte`, whose
 * compile options are among those the model reads (or that do not affect the decided codes), and
 * whose source the reference parser accepts and the converter supports. A source that the
 * reference parser rejects with `svelte_meta_duplicate`, `svelte_meta_invalid_placement` or
 * `svelte_meta_invalid_content` (codes the model decides, but that the reference raises while
 * parsing) is converted through placeholder elements (`metaPlaceholderSource` of convert.js).
 *
 * Comparison (order-independent: the specification does not order early errors): a
 * `compile-error` test with a decided code agrees when `check` reports that code among its
 * errors; the other decided errors that `check` reports for it are listed (`--verbose`) as
 * "additional errors". The run also prints what a model that reports nothing would score.
 *
 * `check-codes` and `check-ext` take the `svelte-ignore` comments of a node from the oracle
 * (`JsStatic.ignores`), and they are not the functions of the theorems about these comments. For a
 * component with a `svelte-ignore` comment or a bidirectional control character, a difference in these
 * two passes is listed and does not fail; a last pass compares all codes of every such component but
 * `css_unused_selector` with those of `check-ignores` (sec-svelte-ignore, sec-text-warnings,
 * tools/lean-check/unified-run.js), and a disagreement there fails. The same holds for a component with a `slot` or
 * `title` element or a `this` attribute: `check-codes` applies the rules for the attributes of regular elements to them
 * too, and the last pass takes the codes of elements and attributes from `check-attrs` (sec-attributes-warnings)
 * and the errors of HandleEndTag from `check-structure`.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { parse } from 'svelte/compiler';
import { decidedByMarkup, rekey, unifiedComponents } from './lean-check/unified-run.js';
import { decidedByIgnores } from './lean-check/js-facts.js';
import { convert, metaPlaceholderSource, Unsupported } from './lean-check/convert.js';
import { astItem, runAst, astCommand } from './lean-syntax/front.js';
import { declarations } from './lean-check/unified.js';
import { a11yPass, hasA11y } from './lean-check/a11y.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');
const LEAN = path.join(ROOT, 'formal/lean');

const args = process.argv.slice(2);
const flag = (n) => args.includes(n);
const opt = (n) => (args.includes(n) ? args[args.indexOf(n) + 1] : undefined);
const filter = opt('--filter');
const front = opt('--front') ?? 'lean';

/** The codes the model decides: the constructors of `SvelteStatic.Code`. */
function decidedCodes() {
	const src = fs.readFileSync(path.join(LEAN, 'SvelteStatic/Diagnostic.lean'), 'utf8');
	const body = src.slice(src.indexOf('inductive Code where'), src.indexOf('deriving', src.indexOf('inductive Code where')));
	return new Set([...body.matchAll(/\|\s*([a-z][a-z0-9_]*)/g)].map((m) => m[1]));
}

/** The codes that the reference parser raises before there is an AST, and the model decides. */
const META_CODES = new Set(['svelte_meta_duplicate', 'svelte_meta_invalid_placement', 'svelte_meta_invalid_content']);

/** Compile options the model reads, and options that do not affect the decided codes. */
const OPTIONS_OK = new Set(['runes', 'customElement', 'experimental', 'dev', 'css', 'generate', 'discloseVersion', 'filename', 'namespace', 'hmr', 'cssHash', 'preserveComments', 'preserveWhitespace', 'fragments']);

function listTests() {
	const out = [];
	const walk = (d) => {
		for (const e of fs.readdirSync(d, { withFileTypes: true })) {
			const p = path.join(d, e.name);
			if (e.isDirectory()) walk(p);
			else if (e.name === 'test.js') out.push(path.dirname(p));
		}
	};
	walk(SUITE);
	return out.sort();
}

function modelCommand() {
	const exe = path.join(LEAN, '.lake/build/bin/svelte-model');
	if (fs.existsSync(exe) && !flag('--interpret')) {
		try {
			const cmds = JSON.parse(execFileSync(exe, ['commands'], { encoding: 'utf8' }));
			if (cmds.some((c) => c.name === 'check' && c.implemented)) return { cmd: exe, args: ['check'], how: 'svelte-model check' };
		} catch {}
	}
	const elan = path.join(ROOT, '.tools/elan');
	const lake = fs.existsSync(path.join(elan, 'bin/lake')) ? path.join(elan, 'bin/lake') : 'lake';
	if (lake !== 'lake') {
		process.env.ELAN_HOME = elan;
		process.env.PATH = `${path.join(elan, 'bin')}:${process.env.PATH}`;
	}
	return { cmd: lake, args: ['env', 'lean', '--run', path.join(ROOT, 'tools/lean-check/run.lean')], how: 'lake env lean --run tools/lean-check/run.lean' };
}

/**
 * The first difference between the Lean abstract syntax and that of convert.js, after the
 * normalizations for the conventions in which they knowingly differ: the source text (convert.js
 * keeps the trailing white space that preprocessing removes), the order and spans of the `this`
 * attribute of `svelte:element` and `svelte:component` (convert.js moves it first), the spans of
 * if branches, await clauses, directive names, snippet parameters and the content of style
 * sheets, `inOpeningTag` of a catch clause in the opening tag (convert.js cannot tell), and the
 * texts of JavaScript fragments (compared by span).
 */
function astDiff(a, b, where = 'component') {
	const SKIP = new Set(['source', 'nameSpan', 'sheet', 'content', 'inOpeningTag', 'text', 'typeParameters']);
	if (Array.isArray(a) && Array.isArray(b)) {
		if (where.endsWith('.attributes')) {
			const norm = (xs) => xs.map((x) => JSON.stringify(stripSpans(x))).sort();
			const na = norm(a);
			const nb = norm(b);
			if (na.join() !== nb.join()) return `${where}: attributes differ: Lean ${na.join(' ')} | convert ${nb.join(' ')}`;
			return null;
		}
		if (a.length !== b.length) return `${where}: length: Lean ${a.length}, convert ${b.length}`;
		for (let i = 0; i < a.length; i++) {
			const d = astDiff(a[i], b[i], `${where}[${i}]`);
			if (d) return d;
		}
		return null;
	}
	if (a && b && typeof a === 'object' && typeof b === 'object') {
		const keys = new Set([...Object.keys(a), ...Object.keys(b)]);
		for (const k of keys) {
			if (SKIP.has(k)) continue;
			if (k === 'span' && (/branches\[\d+\]$/.test(where) || /Clause$/.test(where) || /\.parameters$/.test(where))) continue;
			const d = astDiff(a[k], b[k], `${where}.${k}`);
			if (d) return d;
		}
		return null;
	}
	if (a === b || (a == null && b == null)) return null;
	return `${where}: Lean ${JSON.stringify(a)?.slice(0, 80)}, convert ${JSON.stringify(b)?.slice(0, 80)}`;
}

/** A value without its spans (for the comparison of attribute lists as multisets). */
function stripSpans(v) {
	if (Array.isArray(v)) return v.map(stripSpans);
	if (v && typeof v === 'object') {
		const o = {};
		// the text of a JavaScript fragment (an object with `kind`) is compared by span elsewhere
		for (const k of Object.keys(v).sort()) if (k !== 'span' && k !== 'nameSpan' && !(k === 'text' && 'kind' in v)) o[k] = stripSpans(v[k]);
		return o;
	}
	return v;
}

async function main() {
	const C = decidedCodes();
	const rows = [];
	const outside = {};
	const out = (why) => (outside[why] = (outside[why] ?? 0) + 1);
	let viaPlaceholders = 0;
	for (const dir of listTests()) {
		const rel = path.relative(SUITE, dir);
		if (filter && !rel.includes(filter)) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const t = (await import(pathToFileURL(path.join(dir, 'test.js')))).default;
		const files = fs.readdirSync(dir, { recursive: true }).map(String).filter((f) => f !== 'test.js');
		const comp = files.filter((f) => f.endsWith('.svelte') || /\.svelte\.(js|ts)$/.test(f));
		const group = kind;
		if (comp.length !== 1 || comp[0] !== 'main.svelte') {
			out(`${group}: not a single main.svelte`);
			continue;
		}
		// The model decides diagnostics up to the diagnostic level (sec-conformance-levels); a test
		// of a requirement of the reference level (for example markup.ignore.script-trailing) is
		// outside the subset.
		if (t.level === 'reference') {
			out(`${group}: reference level`);
			continue;
		}
		const co = t.compileOptions ?? {};
		if (Object.keys(co).some((k) => !OPTIONS_OK.has(k)) || (co.experimental && Object.keys(co.experimental).some((k) => k !== 'async')) || typeof co.runes === 'function' || typeof co.customElement === 'function') {
			out(`${group}: compile options outside the subset`);
			continue;
		}
		const source = fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8');
		let input;
		let metaPlaceholders = false;
		try {
			parse(source, { modern: true });
		} catch (e) {
			if (!META_CODES.has(e.code)) {
				if (front === 'lean') {
					// the Lean front end decides it; the JavaScript facts are not available
					rows.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, input: null, source, co, referenceRejects: e.code });
					continue;
				}
				out(`${group}: rejected by the reference parser`);
				continue;
			}
			try {
				parse(metaPlaceholderSource(source), { modern: true });
				metaPlaceholders = true;
			} catch {
				out(`${group}: rejected by the reference parser`);
				continue;
			}
		}
		try {
			input = convert(source, co, { metaPlaceholders });
		} catch (e) {
			if (front === 'lean') {
				rows.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, input: null, source, co });
				continue;
			}
			if (e instanceof Unsupported) out(`${group}: construct not supported by the converter`);
			else {
				out(`${group}: converter failure`);
				if (flag('--verbose')) console.error(rel, e);
			}
			continue;
		}
		if (metaPlaceholders) viaPlaceholders++;
		rows.push({ rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, input, source, co });
	}

	// ---- the Lean front end: preprocessing, the grammar, the abstract syntax, syntax errors ----
	/** rows decided by the Lean front end as syntax errors */
	const syntaxRows = [];
	const astStats = {};
	const astInc = (k) => (astStats[k] = (astStats[k] ?? 0) + 1);
	const astDiffs = [];
	let astHow = '';
	if (front === 'lean') {
		const items = rows.map((r) => astItem(r.source, { fragments: r.input?.syntax.fragments ?? [] }));
		// the answers of the declaration oracle for the classifier of `ast` (sec-annex-d-syntax-rows-failures)
		for (const [i, it] of items.entries()) it.declarations = declarations(rows[i].source, it);
		const cmd = astCommand();
		astHow = cmd.how;
		const outs = await runAst(items, { command: cmd });
		const kept = [];
		rows.forEach((r, i) => {
			const o = outs[i];
			if (!o.ok) {
				syntaxRows.push({ ...r, model: o.error });
				return;
			}
			const conv = r.input;
			const fallback = { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] } };
			const base = conv ?? {
				...fallback,
				options: { runes: r.co.runes ?? null, customElement: !!r.co.customElement, experimentalAsync: !!r.co.experimental?.async }
			};
			if (conv) {
				const d = astDiff(o.component, conv.component);
				if (d) {
					astInc(`differs: ${d.split(':')[0]}`);
					astDiffs.push({ test: r.rel, diff: d });
				} else astInc('same as convert.js (normalized)');
			} else astInc(r.referenceRejects ? 'reference parser rejects; no JavaScript facts' : 'converter fails; no JavaScript facts');
			const rk = rekey(o.component, base.syntax, base.static);
			kept.push({ ...r, input: { ...base, component: o.component, syntax: rk.syntax, static: rk.static }, noFacts: !conv });
		});
		rows.length = 0;
		rows.push(...kept);
	}

	const model = modelCommand();
	const tmp = path.join(LEAN, '.lake', 'lean-check-input.json');
	fs.mkdirSync(path.dirname(tmp), { recursive: true });
	fs.writeFileSync(tmp, JSON.stringify(rows.map((r) => r.input)));
	const t0 = Date.now();
	const res = spawnSync(model.cmd, model.args, { cwd: LEAN, input: fs.readFileSync(tmp), maxBuffer: 1 << 30, encoding: 'utf8' });
	fs.rmSync(tmp, { force: true });
	if (res.status !== 0) {
		console.error(res.error ?? '', res.stdout?.slice(0, 2000), res.stderr?.slice(0, 2000));
		process.exit(2);
	}
	const outputs = JSON.parse(res.stdout);
	const seconds = ((Date.now() - t0) / 1000).toFixed(1);

	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	// what a model that reports no diagnostic would score
	let baseline = 0;
	// agreeing compile-error tests for which `check` reports more decided errors than the expected one
	const additional = [];
	// the decided codes that some test of the subset expects
	const expected = new Set();
	const disagreements = [];
	const perCode = {};
	const pc = (code, k) => ((perCode[code] ??= { agree: 0, disagree: 0 })[k]++);
	rows.forEach((r, i) => {
		const o = outputs[i];
		if (r.noFacts) inc(`${r.kind}: (without JavaScript facts)`);
		if (o.error) {
			inc(`${r.kind}: model input error`);
			disagreements.push({ test: r.rel, why: 'model input error', detail: o.error });
			return;
		}
		const errs = o.diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
		const warns = o.diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code);
		if (r.kind === 'compile-error') {
			const e = r.expectedError;
			if (!C.has(e)) baseline++;
			else expected.add(e);
			if (C.has(e)) {
				if (errs.includes(e)) {
					inc('compile-error, decided code: reported (agree)');
					pc(e, 'agree');
					const extra = errs.filter((c, i) => c !== e || errs.indexOf(e) !== i);
					if (extra.length) additional.push({ test: r.rel, expected: e, additional: extra });
				} else {
					inc('compile-error, decided code: not reported');
					pc(e, 'disagree');
					disagreements.push({ test: r.rel, why: 'expected error not reported', expected: e, model: errs, mode: o.mode });
				}
			} else if (errs.length) {
				inc('compile-error, undecided code: model reports a decided error');
				disagreements.push({ test: r.rel, why: 'other decided error', expected: e, model: errs });
			} else inc('compile-error, undecided code: model reports no error (consistent)');
		} else {
			const expW = (r.expectedWarnings ?? []).filter((w) => C.has(w));
			if (expW.length === 0) baseline++;
			for (const w of expW) expected.add(w);
			if (errs.length) {
				inc(`${r.kind}: model rejects (disagree)`);
				for (const c of errs) pc(c, 'disagree');
				disagreements.push({ test: r.rel, why: 'model rejects an accepted component', model: errs, mode: o.mode });
				return;
			}
			if (r.kind === 'compile' && r.expectedWarnings === undefined) {
				inc('compile (no warning list): model accepts (agree)');
				return;
			}
			const a = [...expW].sort().join(',');
			const b = [...warns].sort().join(',');
			const sa = [...new Set(expW)].sort().join(',');
			const sb = [...new Set(warns)].sort().join(',');
			if (a === b) {
				inc(`${r.kind}: decided warnings agree`);
				for (const c of new Set(expW)) pc(c, 'agree');
			} else if (sa === sb) {
				inc(`${r.kind}: decided warnings agree as sets, not counts`);
				for (const c of new Set(expW)) pc(c, 'agree');
				disagreements.push({ test: r.rel, why: 'warning counts differ', expected: expW, model: warns });
			} else {
				inc(`${r.kind}: decided warnings differ`);
				for (const c of new Set([...expW, ...warns])) pc(c, expW.filter((x) => x === c).length === warns.filter((x) => x === c).length ? 'agree' : 'disagree');
				disagreements.push({ test: r.rel, why: 'warnings differ', expected: expW, model: warns, mode: o.mode });
			}
		}
	});

	if (front === 'lean') {
		console.log(`lean-check-diff: front end Lean (${astHow}); JavaScript facts from tools/lean-check/convert.js; model ${model.how} (${seconds}s)`);
		const se = {};
		const sinc = (k) => (se[k] = (se[k] ?? 0) + 1);
		const seDis = [];
		for (const r of syntaxRows) {
			if (r.kind !== 'compile-error') {
				sinc(`${r.kind}: rejected by the Lean grammar (disagree)`);
				seDis.push({ test: r.rel, expected: 'accepted', model: r.model.code, pos: r.model.pos, stack: r.model.stack?.slice(0, 4) });
			} else if (r.model.code === r.expectedError) sinc('compile-error: syntax error code agrees');
			else {
				sinc('compile-error: syntax error code differs');
				seDis.push({ test: r.rel, expected: r.expectedError, model: r.model.code, pos: r.model.pos, expectedItems: r.model.expected?.slice(0, 4), stack: r.model.stack?.slice(0, 4) });
			}
		}
		console.log(`syntax errors of the Lean grammar: ${syntaxRows.length}`);
		for (const [k, v] of Object.entries(se).sort()) console.log(`  ${k}: ${v}`);
		console.log('abstract syntax of the Lean front end against tools/lean-check/convert.js:');
		for (const [k, v] of Object.entries(astStats).sort()) console.log(`  ${k}: ${v}`);
		if (flag('--verbose')) {
			console.log('syntax error disagreements:');
			for (const d of seDis) console.log('  ' + JSON.stringify(d));
			console.log('abstract syntax differences:');
			for (const d of astDiffs) console.log('  ' + JSON.stringify(d));
		}
	} else console.log(`lean-check-diff: front end svelte/compiler parse -> tools/lean-check/convert.js; model ${model.how} (${seconds}s)`);
	console.log(`decided codes: ${C.size}`);
	console.log(`tests in the subset: ${rows.length} (of which ${viaPlaceholders} converted through placeholder elements)`);
	console.log('outside the subset:');
	for (const [k, v] of Object.entries(outside).sort()) console.log(`  ${k}: ${v}`);
	console.log('results:');
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	const agree = Object.entries(stats).filter(([k]) => /agree|consistent/.test(k) && !/disagree/.test(k)).reduce((a, [, v]) => a + v, 0);
	console.log(`agreement: ${agree} of ${rows.length}; a model that reports nothing: ${baseline} of ${rows.length}`);
	console.log(`agreeing compile-error tests with additional decided errors: ${additional.length}`);
	const untested = [...C].filter((c) => !expected.has(c)).sort();
	console.log(`decided codes that no test in the subset expects: ${untested.length}${untested.length ? ' (' + untested.join(', ') + ')' : ''}`);
	if (flag('--verbose')) {
		console.log('per code (tests that expect or get the code):');
		for (const [k, v] of Object.entries(perCode).sort()) console.log(`  ${k}: ${v.agree} agree, ${v.disagree} disagree`);
		console.log('disagreements:');
		for (const d of disagreements) console.log('  ' + JSON.stringify(d));
		console.log('additional errors (agreeing tests):');
		for (const d of additional) console.log('  ' + JSON.stringify(d));
	}
	const json = opt('--json');
	if (json) fs.writeFileSync(json, JSON.stringify({ stats, outside, perCode, disagreements, additional, baseline }, null, 1));
	// --strict (CI): fail when a test of the subset disagrees with the static semantics of the model.
	if (flag('--strict') && (agree !== rows.length || disagreements.length > 0)) {
		console.error(`lean-check-diff: ${rows.length - agree} disagreement(s)`);
		process.exitCode = 1;
	}
	// The accessibility warnings (`svelte-model a11y`, sec-annex-d-static-a11y), over the same rows.
	const a11yExe = path.join(LEAN, '.lake/build/bin/svelte-model');
	if (fs.existsSync(a11yExe) && hasA11y(a11yExe)) {
		const a = await a11yPass(rows, a11yExe, LEAN, { verbose: flag('--verbose'), suite: SUITE, filter });
		if (flag('--strict') && a.disagreements.length > 0) {
			console.error(`lean-check-diff: ${a.disagreements.length} accessibility disagreement(s)`);
			process.exitCode = 1;
		}
	} else console.log('accessibility warnings: skipped (svelte-model a11y is not built)');
	// The compile codes that `check` does not decide (`svelte-model check-codes`,
	// sec-annex-d-static-codes), over the same rows and the tests left out for their compile options.
	const { codesPass, hasCodes, warningCodes } = await import('./lean-check/codes.js');
	const known = new Map();
	const skip = (/** @type {string} */ source) => {
		if (!known.has(source)) known.set(source, decidedByIgnores(source) || decidedByMarkup(source));
		return known.get(source);
	};
	/** The components that `check-ignores` and `check-attrs` decide. */
	let ignoreRows = [];
	if (fs.existsSync(a11yExe) && hasCodes(a11yExe)) {
		const cp = await codesPass(rows, { exe: a11yExe, leanDir: LEAN, suite: SUITE, root: ROOT, verbose: flag('--verbose'), filter, skip });
		ignoreRows = cp.skipped ?? [];
		if (flag('--strict') && cp.disagreements.length > 0) {
			console.error(`lean-check-diff: ${cp.disagreements.length} compile code disagreement(s)`);
			process.exitCode = 1;
		}
	} else console.log('compile codes: skipped (svelte-model check-codes is not built)');
	// The scope analysis of JavaScript fragments from their ECMAScript syntax trees
	// (`svelte-model check-es`, sec-annex-d-static-es), over the same rows.
	const { esPass, hasEs } = await import('./lean-check/es.js');
	if (fs.existsSync(a11yExe) && hasEs(a11yExe)) {
		const ep = await esPass(rows, outputs, { exe: a11yExe, leanDir: LEAN, verbose: flag('--verbose') });
		if (flag('--strict') && ep.disagreements.length > 0) {
			console.error(`lean-check-diff: ${ep.disagreements.length} scope analysis disagreement(s)`);
			process.exitCode = 1;
		}
	} else console.log('scope analysis of JavaScript fragments: skipped (svelte-model check-es is not built)');
	// The codes decided over the ECMAScript syntax trees (`svelte-model check-ext`), and Svelte
	// modules (`svelte-model check-module`), sec-annex-d-static-es.
	if (fs.existsSync(a11yExe) && hasEs(a11yExe)) {
		const { extPass, modulePass } = await import('./lean-check/es.js');
		const xp = await extPass(rows, { exe: a11yExe, leanDir: LEAN, verbose: flag('--verbose'), skip });
		const mp = await modulePass(SUITE, { exe: a11yExe, leanDir: LEAN, verbose: flag('--verbose'), filter });
		if (flag('--strict') && xp.disagreements.length + mp.disagreements.length > 0) {
			console.error(`lean-check-diff: ${xp.disagreements.length + mp.disagreements.length} disagreement(s) of check-ext and check-module`);
			process.exitCode = 1;
		}
	}
	// The components with svelte-ignore comments, bidirectional control characters, slot or title elements or `this`
	// attributes (`svelte-model check-ignores`, sec-svelte-ignore, and `check-attrs`, sec-attributes-warnings).
	if (ignoreRows.length) {
		const { compareCodes } = await import('./lean-check/es.js');
		const { a11yCodes } = await import('./lean-check/a11y.js');
		const warnings = warningCodes(ROOT);
		const comps = ignoreRows.map((/** @type {any} */ r) => ({ rel: r.rel, kind: r.kind, expectedError: r.expectedError, expectedWarnings: r.expectedWarnings, source: r.source, co: r.co ?? {}, filename: path.join(SUITE, r.rel, 'main.svelte') }));
		await unifiedComponents(comps, { warnings, a11y: a11yCodes(LEAN), ignores: true, markup: true, closing: true });
		const all = { has: (/** @type {string} */ c) => c !== 'css_unused_selector' };
		const bad = [];
		for (const r of comps) {
			const why = r.syntax ? (r.kind === 'compile-error' && r.syntax.code === r.expectedError ? null : `syntax error ${r.syntax.code}`) : r.out.error ?? compareCodes(r.kind, r.expectedError, r.expectedWarnings, r.out.diagnostics, all);
			if (why) bad.push({ test: r.rel, why });
		}
		console.log(`components with svelte-ignore comments, bidirectional control characters, slot or title elements or this attributes (svelte-model check-ignores and check-attrs): ${comps.length} tests, agreement ${comps.length - bad.length}`);
		for (const d of bad) console.log('  ' + JSON.stringify(d).slice(0, 600));
		if (flag('--strict') && bad.length > 0) {
			console.error(`lean-check-diff: ${bad.length} disagreement(s) of check-ignores and check-attrs`);
			process.exitCode = 1;
		}
	}
}

main();
