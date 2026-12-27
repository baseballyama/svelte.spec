/**
 * The pipeline of the unified check (formal/lean/SvelteStatic/UnifiedCommand.lean,
 * sec-annex-d-static-unified), shared by tools/lean-check-unified.js and
 * tools/gen-lean-static-unified-tests.js.
 *
 * `unifiedComponents(rows, { warnings, a11y })`: for each `{ source, co, filename }`, the Lean
 * front end (`ast-int`), with the codes of `component-code` and `css-code` for the source texts that it
 * rejects, then the facts of
 * convert.js, codes.js, es.js, a11y.js and unified.js re-keyed to the Lean abstract syntax, then
 * `check-unified`. Sets on each row `syntax` (the syntax error of `ast-int`) or `out` (the output
 * of `check-unified`), and `facts`. With `ignores: true`, the diagnostics of `out` are those of
 * `check-ignores` (sec-svelte-ignore, SvelteStatic/Pkg02Markup05Check.lean) where the reference parser
 * accepts the source text: there the comments and the literals of the JavaScript are the syntax of
 * js-facts.js, and Lean decides what they suppress and what bidirectional control characters they have.
 * With `events: true`, the three codes of event attributes (EVENT_CODES) are those of `check-events`
 * (sec-event-attributes-early-errors, sec-event-attributes-warnings, SvelteStatic/Pkg12Events06.lean):
 * `check`, which `check-unified` uses, is only approximate for them, and every other code of
 * `check-events` is that of `check` (`checkEvents_other`). A warning that `check-ignores` suppresses
 * stays suppressed. With `markup: true`, the codes of the elements and attributes (MARKUP_CODES) are those
 * of `check-attrs` (sec-attributes-early-errors, sec-attributes-warnings, SvelteStatic/Pkg02Markup07.lean)
 * in the same way: `check-codes` and `check-unified` also apply these rules to legacy slot elements and title
 * elements and to the `this` attribute of `svelte:element` and `svelte:component`. With `closing: true`, a source text that the grammar matches and for which
 * HandleEndTag throws an error (`closing` of SvelteStatic/Pkg02Markup06.lean, `check-structure`) is a
 * rejected one: its code is set in `syntax`. `source-code` gives `element_unclosed` for every element that is
 * not closed; for a source text with a `slot` or `title` element, which can be a legacy slot element or a
 * title element of `svelte:head` (`block_unclosed`, markup.error.element-unclosed), the code is that of
 * `compile-verdict` (SvelteElements/Pkg00Front12Command.lean).
 *
 * `unifiedModules(rows, { warnings, ignores })`: for each `{ source, co, filename }`, the tree of acorn
 * (es.js), the side table and the compile options that the harness passes to `compileModule`
 * (those of the test with `filename`, `generate` and `dev`, tests/harness/compile.js) and the
 * warning codes that `warningFilter` filters, then `check-module-unified`. Sets on each row
 * `acornRejects` or `out`. With `ignores: true`, the warnings of a module with `svelte-ignore` comments or
 * bidirectional control characters are those of module-warnings.js.
 */
import path from 'node:path';
import { parseExpressionAt } from 'acorn';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from './convert.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';
import { codesInput, optValue } from './codes.js';
import { extInput, moduleInput } from './es.js';
import { a11yExtras } from './a11y.js';
import { jsFacts } from './js-facts.js';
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

/**
 * Re-key the answers of the JavaScript oracles, computed by convert.js for the fragments of its
 * abstract syntax, to the fragments of the Lean abstract syntax: a Lean fragment without an entry
 * of its kind and span takes the entry of the same kind whose span is the largest one inside it,
 * when what is outside is only white space and parentheses (the parameter list of a snippet
 * includes its parentheses, sec-snippet-block-syntax; convert.js leaves them out).
 */
export function rekey(component, syntax, stat) {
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
			// the Lean pattern contains its type annotation, that of convert.js does not
			if (f.kind === 'pattern' && /^\s*:/.test(bare(post))) return /^\s*$/.test(bare(pre));
			return /^[\s(]*$/.test(bare(pre)) && /^[\s)]*$/.test(bare(post));
		};
		const best = (m) => [...m.values()].filter((e) => inside(e) && trivial(e)).sort((x, y) => y.span.stop - y.span.start - (x.span.stop - x.span.start))[0];
		if (!frags.has(k)) {
			const e = best(frags);
			if (e) extraF.push({ ...e, span: f.span, from: e.span });
		}
		if (!bound.has(k)) {
			const e = best(bound);
			if (e) extraB.push({ ...e, span: f.span });
		}
	}
	// the labels of a parameter list are those of its text without the parentheses (`JsStatic.dollarLabels`)
	const labels = [...(stat.labels ?? [])];
	for (const e of extraF) {
		const l = (stat.labels ?? []).find((x) => x.kind === e.kind && x.span.start === e.from.start && x.span.stop === e.from.stop);
		if (l) labels.push({ ...l, span: e.span });
	}
	return { syntax: { ...syntax, fragments: [...syntax.fragments, ...extraF.map(({ from, ...e }) => e)] }, static: { ...stat, bound: [...stat.bound, ...extraB], labels } };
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

/**
 * The positions of the expressions whose parse fails at the `/>` of a self-closing tag, or directly
 * after its `/`, or in a regular expression literal that begins with it
 * (markup.error.expression-runs-on): what the ECMAScript parser answers to `component-code`.
 * @param {string} source
 */
export function selfClosing(source) {
	const out = [];
	for (const m of source.matchAll(/\{\s*(?:\.\.\.)?/g)) {
		const a = m.index + m[0].length;
		try {
			parseExpressionAt(source, a, { ecmaVersion: 'latest', sourceType: 'module', allowAwaitOutsideFunction: true });
		} catch (e) {
			const pos = /** @type {any} */ (e).pos;
			if (source.startsWith('/>', pos) || (pos > a && source.startsWith('/>', pos - 1))) out.push([...source.slice(0, a)].length);
		}
	}
	return out;
}

/**
 * The input of `css-code` when the farthest failure `pos` (in code points) is in the content of a
 * `style` element, or null.
 * @param {string} source
 * @param {number} pos
 */
function styleContent(source, pos) {
	const at = [...source].slice(0, pos).join('').length;
	for (const m of source.matchAll(/<style(?:\s[^>]*)?>/g)) {
		const a = m.index + m[0].length;
		const end = source.indexOf('</style', a);
		if (a <= at && (end < 0 || at <= end)) return { before: source.slice(0, a), content: source.slice(a) };
	}
	return null;
}

/** The codes that `check-events` decides (`EventCode`, SvelteStatic/Pkg12Events06.lean). */
const EVENT_CODES = new Set(['attribute_invalid_event_handler', 'mixed_event_handler_syntaxes', 'attribute_global_event_reference']);

/** The codes that `check-attrs` decides (`markupCode` and `attribute_duplicate`, SvelteStatic/Pkg02Markup07.lean). */
const MARKUP_CODES = new Set([
	'attribute_unquoted_sequence', 'attribute_invalid_sequence_expression', 'attribute_avoid_is', 'textarea_invalid_content',
	'attribute_invalid_name', 'attribute_illegal_colon', 'attribute_invalid_property_name', 'attribute_quoted',
	'element_invalid_self_closing_tag', 'component_name_lowercase', 'svelte_meta_invalid_tag', 'attribute_duplicate'
]);

/**
 * Whether `check-attrs` can differ from `check-codes` for a component: it has a `slot` or `title` element or a
 * `this` attribute (sec-classifyelement, sec-svelte-element-static-semantics).
 * @param {string} source
 */
export const decidedByMarkup = (source) => /<(?:slot|title)[\s/>]|\sthis\s*=/.test(source);

/** `ast-int`, then `check-unified`, for components (see the file comment). */
export async function unifiedComponents(comps, { warnings, a11y, ignores = false, events = false, markup = false, closing = false }) {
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
	// the codes of the syntax errors: `component-code`, and `css-code` for the content of a style element,
	// the functions of the theorems about the codes (sec-annex-d-syntax-errors-int)
	const rejected = comps.map((_, i) => i).filter((i) => !asts[i].ok);
	const codes = rejected.length ? run('source-code', { items: rejected.map((i) => ({ ...items[i], selfClosing: selfClosing(comps[i].source) })) }).map((/** @type {any} */ o) => o.code) : [];
	const syntaxCode = new Map(rejected.map((i, k) => [i, codes[k]]));
	const sheets = rejected.filter((i) => asts[i].error.stack?.includes('StyleElement') && styleContent(comps[i].source, asts[i].error.pos));
	const css = sheets.length ? run('css-code', sheets.map((i) => styleContent(comps[i].source, asts[i].error.pos))) : [];
	sheets.forEach((i, k) => css[k].code && syntaxCode.set(i, css[k].code));
	const inputs = [];
	const idx = [];
	comps.forEach((r, i) => {
		const o = asts[i];
		if (!o.ok) {
			r.syntax = { ...o.error, code: syntaxCode.get(i) ?? o.error.code };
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
		const ax = a11yExtras(input.component, r.co, a11y, r.filename);
		inputs.push({ ...input, es, renderer: ax.renderer, text: ax.text, filtered: [...new Set([...(input.filtered ?? []), ...ax.filtered])], side: sideTable(r.source) });
		idx.push(i);
	});
	const outs = inputs.length ? run('check-unified', inputs) : [];
	outs.forEach((o, j) => (comps[idx[j]].out = o));
	if (ignores) {
		/** @type {Array<{ row: any, input: any }>} */
		const list = [];
		outs.forEach((o, j) => {
			if (o.error) return;
			const row = comps[idx[j]];
			try {
				list.push({ row, input: { ...inputs[j], js: jsFacts(row.source) } });
			} catch {} // the reference parser rejects the source text
		});
		const res = list.length ? run('check-ignores', list.map((e) => e.input)) : [];
		res.forEach((o, k) => (list[k].row.out = o.error ? o : { ...list[k].row.out, diagnostics: o.diagnostics }));
	}
	if (closing) {
		const res = inputs.length ? run('check-structure', inputs) : [];
		res.forEach((o, j) => {
			if (o.closing?.error) comps[idx[j]].syntax = { code: o.closing.error };
		});
		const open = comps.filter((r) => r.syntax?.code === 'element_unclosed' && /<(?:slot|title)[\s/>]/.test(r.source));
		if (open.length) {
			const { verdicts } = await import('../lean-packages/lib/00-front-12-inputs.js');
			(await verdicts(open.map((r) => ({ source: r.source, options: r.co })))).forEach((/** @type {any} */ v, k) => {
				if (v.error || !v.code) throw new Error(`compile-verdict: ${JSON.stringify(v).slice(0, 300)}`);
				open[k].syntax = { ...open[k].syntax, code: v.code };
			});
		}
	}
	/** The codes `decides` of `row.out` are replaced by those of the command `cmd`. */
	const replace = (/** @type {string} */ cmd, /** @type {Set<string>} */ decides) => {
		const place = (/** @type {any} */ d) => `${d.code}:${d.span.start}:${d.span.stop}`;
		const res = inputs.length ? run(cmd, inputs) : [];
		res.forEach((o, j) => {
			const row = comps[idx[j]];
			if (o.error || row.out.error) return;
			const kept = new Set(row.out.diagnostics.map(place));
			const suppressed = new Set(outs[j].diagnostics.map(place).filter((/** @type {string} */ p) => !kept.has(p)));
			const filtered = new Set(inputs[j].filtered ?? []);
			const decided = o.diagnostics.filter((/** @type {any} */ d) => decides.has(d.code) && !suppressed.has(place(d)) && !(d.severity === 'warning' && filtered.has(d.code)));
			row.out = { ...row.out, diagnostics: [...row.out.diagnostics.filter((/** @type {any} */ d) => !decides.has(d.code)), ...decided] };
		});
	};
	if (events) replace('check-events', EVENT_CODES);
	if (markup) replace('check-attrs', MARKUP_CODES);
	return comps;
}

/** `check-module-unified` for Svelte modules (see the file comment). */
export async function unifiedModules(mods, { warnings, ignores = false }) {
	const minputs = [];
	const midx = [];
	for (const [i, r] of mods.entries()) {
		try {
			const m = await moduleInput(r.source);
			// the options that the harness passes to compileModule (tests/harness/compile.js)
			const co = { ...r.co, filename: r.filename, generate: 'client', dev: false };
			minputs.push({ ...m, experimentalAsync: !!r.co.experimental?.async, side: await moduleSideTable(r.source), compileOptions: optValue(co, r.filename), filtered: filteredBy(r.co, warnings, r.filename) });
			midx.push(i);
		} catch {
			r.acornRejects = true;
		}
	}
	const mouts = minputs.length ? run('check-module-unified', minputs) : [];
	mouts.forEach((o, j) => (mods[midx[j]].out = o));
	if (ignores) {
		const { decideModuleWarnings } = await import('./module-warnings.js');
		await decideModuleWarnings(mods);
		mods.forEach((r) => {
			const filtered = new Set(filteredBy(r.co, warnings, r.filename));
			if (r.out?.diagnostics && filtered.size) r.out.diagnostics = r.out.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error' || !filtered.has(d.code));
		});
	}
	return mods;
}
