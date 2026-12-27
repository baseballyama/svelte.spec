/**
 * Differential test of the unified check of the Lean static semantics (formal/lean/SvelteStatic,
 * Unified.lean, UnifiedModule.lean, UnifiedNames.lean, UnifiedFull.lean, UnifiedWF.lean and UnifiedEarly.lean, `svelte-model ast-int`, `check-unified` and
 * `check-module-unified`) against the conformance suite: every compile code of Annex C, from the
 * source text. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
 *
 *   node tools/lean-check-unified.js [--filter substring] [--verbose] [--strict] [--json out.json]
 *
 * The subset: every `compile`, `compile-warning` and `compile-error` test whose entry is
 * `main.svelte` or `main.svelte.js` (other files of the test are not compiled by the harness and
 * are ignored), that is not of the reference level, with any compile options.
 *
 * A component is parsed by the Lean front end with the classifier of sec-annex-d-syntax-errors-int
 * (`ast-int`: preprocessing, the grammar, `constructFull` with style sheets, `syntaxErrorInt`); a
 * source text that it rejects is compared through the code of its syntax error. The JavaScript
 * facts that the analysis does not compute (shapes, sites, bound names, comments, the answers of
 * `JsCodes` and `JsText`) come from tools/lean-check/convert.js, codes.js and a11y.js, re-keyed to
 * the fragments of the Lean abstract syntax; the syntax trees of the groups from es.js; the side
 * table from unified.js (pipeline in tools/lean-check/unified-run.js). `check-unified` then gives every code, and `check-ignores`
 * those that `svelte-ignore` comments leave, with the warnings about bidirectional control characters; the three codes
 * of event attributes come from `check-events` (Pkg12Events06.lean) and those of the elements and attributes from
 * `check-attrs` (Pkg02Markup07.lean), which are exact for them. An end tag that
 * would close a legacy slot element or a title element of `svelte:head` implicitly is an error of `closing`
 * (`check-structure`, Pkg02Markup06.lean): the grammar alone accepts it. A Svelte module is read by acorn
 * (a source text that acorn rejects is a `js_parse_error`), and `check-module-unified` gives every
 * code; the warnings of a module with `svelte-ignore` comments or bidirectional control characters come
 * from `pkg-00-front-13` (tools/lean-check/module-warnings.js).
 *
 * Comparison over every compile code but `css_unused_selector` (decided by SvelteStyle): a
 * `compile-error` test agrees when the expected code is among the model's errors; any other test
 * when the model reports no error and, if it lists warnings, the multisets of warnings are equal.
 * Agreement is reported apart for the independent tests and for the `90-formal-*` tests generated
 * from the Lean models (whose agreement is partly circular). Also reported, outside the agreement:
 * the compile-error tests where the model reports codes besides the expected one; the tests that
 * do not list warnings, whose warnings are compared with those of the reference compiler
 * (`svelte/compiler`, with the options of tests/harness/compile.js; the compile-option warnings
 * whose repetition is implementation-defined, ONCE_PER_PROCESS, are left out); the components
 * whose JavaScript facts are missing because the reference parser rejects the source text; and
 * the components whose syntax trees are not well-formed (`treesWellFormed`, the hypothesis
 * `TreesWF` of formal/lean/SvelteStatic/UnifiedWF.lean).
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { warningCodes } from './lean-check/codes.js';
import { a11yCodes } from './lean-check/a11y.js';
import { unifiedComponents, unifiedModules } from './lean-check/unified-run.js';
import { compile as svelteCompile, compileModule as svelteCompileModule } from 'svelte/compiler';
import { ONCE_PER_PROCESS } from '../tests/harness/compile.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');
const LEAN = path.join(ROOT, 'formal/lean');
const args = process.argv.slice(2);
const flag = (n) => args.includes(n);
const opt = (n) => (args.includes(n) ? args[args.indexOf(n) + 1] : undefined);
const filter = opt('--filter');
const NOT_DECIDED = new Set(['css_unused_selector']);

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

function compare(r, diagnostics) {
	const errs = diagnostics.filter((d) => d.severity === 'error').map((d) => d.code);
	const warns = diagnostics.filter((d) => d.severity === 'warning').map((d) => d.code).filter((c) => !NOT_DECIDED.has(c));
	if (r.kind === 'compile-error') return errs.includes(r.expectedError) ? null : `expected ${r.expectedError}, model errors ${JSON.stringify(errs)}`;
	if (errs.length) return `model rejects: ${JSON.stringify(errs)}`;
	if (r.expectedWarnings === undefined) return null;
	const a = r.expectedWarnings.filter((w) => !NOT_DECIDED.has(w)).sort().join(',');
	const b = [...warns].sort().join(',');
	return a === b ? null : `warnings: expected [${a}], model [${b}]`;
}

async function main() {
	const warnings = warningCodes(ROOT);
	const a11y = a11yCodes(LEAN);
	const comps = [];
	const mods = [];
	const outside = {};
	const out = (k) => (outside[k] = (outside[k] ?? 0) + 1);
	for (const dir of listTests()) {
		const rel = path.relative(SUITE, dir);
		if (filter && !rel.includes(filter)) continue;
		const src = fs.readFileSync(path.join(dir, 'test.js'), 'utf8');
		const kind = /kind:\s*['"](compile-error|compile-warning|compile)['"]/.exec(src)?.[1];
		if (!kind) continue;
		const t = (await import(pathToFileURL(path.join(dir, 'test.js')))).default;
		if (t.level === 'reference') {
			out('reference level');
			continue;
		}
		const co = { ...(t.compileOptions ?? {}) };
		const dev = !!co.dev;
		delete co.dev;
		const row = { rel, kind, expectedError: t.error?.code, expectedWarnings: t.warnings, co, dev };
		if (fs.existsSync(path.join(dir, 'main.svelte'))) comps.push({ ...row, source: fs.readFileSync(path.join(dir, 'main.svelte'), 'utf8'), filename: path.join(dir, 'main.svelte') });
		else if (fs.existsSync(path.join(dir, 'main.svelte.js'))) mods.push({ ...row, source: fs.readFileSync(path.join(dir, 'main.svelte.js'), 'utf8'), filename: path.join(dir, 'main.svelte.js') });
		else out('entry is not main.svelte or main.svelte.js');
	}

	// ---- components: ast-int, then check-unified ----
	const stats = {};
	const inc = (k) => (stats[k] = (stats[k] ?? 0) + 1);
	const disagreements = [];
	const t0 = Date.now();
	await unifiedComponents(comps, { warnings, a11y, ignores: true, events: true, markup: true, closing: true });
	const secs = ((Date.now() - t0) / 1000).toFixed(1);
	for (const r of comps) {
		const group = r.rel.startsWith('90-formal-') ? 'generated' : 'independent';
		if (r.syntax) {
			const ok = r.kind === 'compile-error' && r.syntax.code === r.expectedError;
			inc(`${group} component, syntax error of ast-int: ${ok ? 'agree' : 'disagree'}`);
			if (!ok) disagreements.push({ test: r.rel, why: `syntax error ${r.syntax.code}, expected ${r.expectedError ?? r.kind}` });
			continue;
		}
		if (r.out.error) {
			inc(`${group} component: model input error`);
			disagreements.push({ test: r.rel, why: r.out.error });
			continue;
		}
		const d = compare(r, r.out.diagnostics);
		inc(`${group} component${r.facts ? '' : ' (without JavaScript facts)'}: ${d ? 'disagree' : 'agree'}`);
		if (d) disagreements.push({ test: r.rel, why: d });
	}

	// ---- Svelte modules: check-module-unified ----
	await unifiedModules(mods, { warnings, ignores: true });
	for (const r of mods) {
		const group = r.rel.startsWith('90-formal-') ? 'generated' : 'independent';
		if (r.acornRejects) {
			const ok = r.kind === 'compile-error' && r.expectedError === 'js_parse_error';
			inc(`${group} module, rejected by acorn: ${ok ? 'agree (js_parse_error)' : 'disagree'}`);
			if (!ok) disagreements.push({ test: r.rel, why: `acorn rejects, expected ${r.expectedError ?? r.kind}` });
			continue;
		}
		const d = compare(r, r.out.diagnostics ?? []);
		inc(`${group} module: ${d ? 'disagree' : 'agree'}`);
		if (d) disagreements.push({ test: r.rel, why: d });
	}

	// ---- outside the agreement ----
	const extra = { errorsBeyondExpected: [], unasserted: 0, unassertedDisagree: [], noFacts: {}, notWellFormed: [] };
	const reference = (r, isModule) => {
		try {
			const res = isModule
				? svelteCompileModule(r.source, { ...r.co, filename: r.filename, generate: 'client', dev: r.dev })
				: svelteCompile(r.source, { ...r.co, filename: r.filename, generate: 'client', dev: r.dev });
			return res.warnings.map((w) => w.code);
		} catch {
			return null;
		}
	};
	const once = new Set(ONCE_PER_PROCESS.keys());
	for (const [list, isModule] of [[comps, false], [mods, true]]) {
		for (const r of list) {
			if (!r.out || r.out.error) continue;
			const ds = r.out.diagnostics ?? [];
			const errs = ds.filter((d) => d.severity === 'error').map((d) => d.code);
			if (!isModule && r.facts === false) extra.noFacts[r.kind] = (extra.noFacts[r.kind] ?? 0) + 1;
			if (!isModule && r.out.treesWellFormed === false) extra.notWellFormed.push(r.rel);
			if (r.kind === 'compile-error') {
				const others = [...new Set(errs.filter((c) => c !== r.expectedError))];
				if (errs.includes(r.expectedError) && others.length) extra.errorsBeyondExpected.push({ test: r.rel, others });
				continue;
			}
			if (r.expectedWarnings !== undefined || errs.length) continue;
			const ref = reference(r, isModule);
			if (!ref) continue;
			extra.unasserted++;
			const norm = (l) => l.filter((c) => !NOT_DECIDED.has(c) && !once.has(c)).sort().join(',');
			const a = norm(ref);
			const b = norm(ds.filter((d) => d.severity === 'warning').map((d) => d.code));
			if (a !== b) extra.unassertedDisagree.push({ test: r.rel, why: `warnings: reference [${a}], model [${b}]` });
		}
	}

	console.log(`lean-check-unified: ${comps.length} components (ast-int, check-unified ${secs}s), ${mods.length} Svelte modules (check-module-unified)`);
	console.log('outside the subset:');
	for (const [k, v] of Object.entries(outside).sort()) console.log(`  ${k}: ${v}`);
	console.log('results:');
	for (const [k, v] of Object.entries(stats).sort()) console.log(`  ${k}: ${v}`);
	const total = comps.length + mods.length;
	const gen = [...comps, ...mods].filter((r) => r.rel.startsWith('90-formal-')).length;
	const genDis = disagreements.filter((d) => d.test.startsWith('90-formal-')).length;
	console.log(`agreement: ${total - disagreements.length} of ${total}`);
	console.log(`  independent tests: ${total - gen - (disagreements.length - genDis)} of ${total - gen}`);
	console.log(`  generated tests (90-formal-*, partly circular): ${gen - genDis} of ${gen}`);
	console.log('outside the agreement:');
	console.log(`  compile-error tests where the model also reports other error codes: ${extra.errorsBeyondExpected.length}`);
	console.log(`  tests that list no warnings, warnings compared with the reference compiler: ${extra.unasserted - extra.unassertedDisagree.length} of ${extra.unasserted} agree`);
	console.log(`  components without JavaScript facts (the reference parser rejects the source text), by kind: ${JSON.stringify(extra.noFacts)}`);
	console.log(`  components whose syntax trees are not well-formed (TreesWF false): ${extra.notWellFormed.length}`);
	if (flag('--verbose')) {
		for (const d of extra.errorsBeyondExpected) console.log('  extra errors ' + JSON.stringify(d).slice(0, 300));
		for (const d of extra.unassertedDisagree) console.log('  unasserted ' + JSON.stringify(d).slice(0, 300));
		for (const d of extra.notWellFormed) console.log('  not well-formed ' + d);
	}
	const shown = flag('--verbose') ? disagreements : disagreements.slice(0, 60);
	for (const d of shown) console.log('  ' + JSON.stringify(d).slice(0, 400));
	if (opt('--json')) fs.writeFileSync(opt('--json'), JSON.stringify({ stats, outside, disagreements, extra }, null, 1));
	if (flag('--strict') && disagreements.length) process.exitCode = 1;
}

main();
