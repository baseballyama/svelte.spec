/**
 * The pipeline of the unified check (formal/lean/SvelteStatic/UnifiedCommand.lean,
 * sec-annex-d-static-unified), shared by tools/lean-check-unified.js and
 * tools/gen-lean-static-unified-tests.js.
 *
 * `unifiedComponents(rows, { warnings, a11y })`: for each `{ source, co, filename }`, the Lean
 * front end with the classifier of sec-annex-d-syntax-errors-int (`ast-int`), then the facts of
 * convert.js, codes.js, es.js, a11y.js and unified.js re-keyed to the Lean abstract syntax, then
 * `check-unified`. Sets on each row `syntax` (the syntax error of `ast-int`) or `out` (the output
 * of `check-unified`), and `facts`.
 *
 * `unifiedModules(rows, { warnings })`: for each `{ source, co, filename }`, the tree of acorn
 * (es.js), the side table and the compile options that the harness passes to `compileModule`
 * (`filename`, `generate`, `dev`, and `experimental` and `rootDir` when they are truthy,
 * tests/harness/compile.js), then `check-module-unified`. Sets on each row
 * `acornRejects` or `out`.
 */
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from './convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { codesInput, optValue } from './codes.js';
import { extInput, moduleInput } from './es.js';
import { a11yExtras } from './a11y.js';
import { sideTable, moduleSideTable, declarations, parenIgnores } from './unified.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const LEAN = path.join(ROOT, 'formal/lean');

function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/** The re-keying of tools/lean-check-diff.js (the answers of convert.js to the Lean fragments). */
function rekey(component, syntax, stat) {
	const key = (k, sp) => `${k}:${sp.start}:${sp.stop}`;
	const frags = new Map(syntax.fragments.map((e) => [key(e.kind, e.span), e]));
	const bound = new Map(stat.bound.map((e) => [key(e.kind, e.span), e]));
	const extraF = [];
	const extraB = [];
	for (const f of jsFragments(component)) {
		const k = key(f.kind, f.span);
		const inside = (e) => e.kind === f.kind && e.span.start >= f.span.start && e.span.stop <= f.span.stop;
		const trivial = (e) => {
			const a = [...f.text];
			const pre = a.slice(0, e.span.start - f.span.start).join('');
			const post = a.slice(e.span.stop - f.span.start).join('');
			const bare = (t) => t.replace(/\/\*[\s\S]*?\*\//g, ' ').replace(/\/\/[^\n]*/g, ' ');
			return /^[\s(]*$/.test(bare(pre)) && /^[\s)]*$/.test(bare(post));
		};
		const best = (m) => [...m.values()].filter((e) => inside(e) && trivial(e)).sort((x, y) => y.span.stop - y.span.start - (x.span.stop - x.span.start))[0];
		if (!frags.has(k)) {
			const e = best(frags);
			if (e) extraF.push({ ...e, span: f.span });
		}
		if (!bound.has(k)) {
			const e = best(bound);
			if (e) extraB.push({ ...e, span: f.span });
		}
	}
	return { syntax: { ...syntax, fragments: [...syntax.fragments, ...extraF] }, static: { ...stat, bound: [...stat.bound, ...extraB] } };
}

export function run(cmd, inputs) {
	const res = spawnSync(BIN, [cmd], { cwd: LEAN, input: JSON.stringify(inputs), maxBuffer: 1 << 30, encoding: 'utf8' });
	if (res.status !== 0) throw new Error(`svelte-model ${cmd} failed: ${res.stdout?.slice(0, 1000)} ${res.stderr?.slice(0, 1000)}`);
	return JSON.parse(res.stdout);
}


/** The warning codes that the `warningFilter` option filters (options.compile.warning-filter). */
export function filteredBy(co, warnings, filename) {
	if (typeof co.warningFilter !== 'function') return [];
	return warnings.filter((code) => {
		try {
			return !co.warningFilter({ code, message: '', filename });
		} catch {
			return false;
		}
	});
}

/** `ast-int`, then `check-unified`, for components (see the file comment). */
export async function unifiedComponents(comps, { warnings, a11y }) {
	const items = comps.map((r) => {
		let conv = null;
		try {
			conv = convert(r.source, r.co);
		} catch {}
		r.conv = conv;
		const it = astItem(r.source, { fragments: conv?.syntax.fragments ?? [] });
		return { ...it, declarations: declarations(r.source, it) };
	});
	const asts = items.length ? await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } }) : [];
	const inputs = [];
	const idx = [];
	comps.forEach((r, i) => {
		const o = asts[i];
		if (!o.ok) {
			r.syntax = o.error;
			return;
		}
		const base = r.conv ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
		const rk = rekey(o.component, base.syntax, base.static);
		let input = { ...base, component: o.component, syntax: rk.syntax, static: rk.static };
		const sheets = o.component.styles.map((s) => s.sheet);
		try {
			input = codesInput(input, r.source, r.co, { filename: r.filename, warnings });
			// the style sheets of the Lean front end (constructFull), not those of the reference parser
			input.component.styles.forEach((s, k) => (s.sheet = sheets[k]));
		} catch (e) {
			r.inputError = String(e);
		}
		// markup.ignore.script for a parenthesized expression (tools/lean-check/unified.js)
		const ign = new Map((input.static.ignores ?? []).map((e) => [`${e.span.start}:${e.span.stop}`, { ...e, comments: [...e.comments] }]));
		for (const e of parenIgnores(r.source)) {
			const k = `${e.span.start}:${e.span.stop}`;
			if (!ign.has(k)) ign.set(k, e);
			else for (const c of e.comments) if (!ign.get(k).comments.includes(c)) ign.get(k).comments.push(c);
		}
		input = { ...input, static: { ...input.static, ignores: [...ign.values()] } };
		let es = [];
		try {
			es = extInput(input, r.source).es;
			r.facts = !!r.conv;
		} catch {
			r.facts = false;
		}
		const ax = a11yExtras(input.component, r.co, a11y);
		inputs.push({ ...input, es, renderer: ax.renderer, text: ax.text, filtered: [...new Set([...(input.filtered ?? []), ...ax.filtered])], side: sideTable(r.source) });
		idx.push(i);
	});
	const outs = inputs.length ? run('check-unified', inputs) : [];
	outs.forEach((o, j) => (comps[idx[j]].out = o));
	return comps;
}

/** `check-module-unified` for Svelte modules (see the file comment). */
export async function unifiedModules(mods, { warnings }) {
	const minputs = [];
	const midx = [];
	for (const [i, r] of mods.entries()) {
		try {
			const m = await moduleInput(r.source);
			// the options that the harness passes to compileModule (tests/harness/compile.js)
			const co = { filename: r.filename, generate: 'client', dev: false };
			if (r.co.experimental) co.experimental = r.co.experimental;
			if (r.co.rootDir) co.rootDir = r.co.rootDir;
			minputs.push({ ...m, experimentalAsync: !!r.co.experimental?.async, side: await moduleSideTable(r.source), compileOptions: optValue(co, r.filename), filtered: [] });
			midx.push(i);
		} catch {
			r.acornRejects = true;
		}
	}
	const mouts = minputs.length ? run('check-module-unified', minputs) : [];
	mouts.forEach((o, j) => (mods[midx[j]].out = o));
	return mods;
}
