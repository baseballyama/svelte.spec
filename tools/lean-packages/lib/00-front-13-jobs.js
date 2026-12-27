/**
 * The input of `svelte-model pkg-00-front-13` (formal/lean/SvelteElements/Pkg00Front13Command.lean, Annex D):
 * for each source text, the abstract syntax of the Lean front end and the answers of the oracles about its
 * JavaScript. Used by tools/lean-packages/00-front-13.js.
 */
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../../lean-check/convert.js';
import { codesInput, optValue } from '../../lean-check/codes.js';
import { extInput, moduleInput } from '../../lean-check/es.js';
import { a11yExtras } from '../../lean-check/a11y.js';
import { sideTable, moduleSideTable, declarations } from '../../lean-check/unified.js';
import { rekey } from '../../lean-check/unified-run.js';
import { jsFacts } from '../../lean-check/js-facts.js';
import { astItem, runAst, BIN } from '../../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../..');

/**
 * A source to compile: its text, whether it is a Svelte module, its compile options, and the codes for which its
 * `warningFilter` option (if `filtered` is present) returns false.
 * @typedef {{ source: string, module?: boolean, options?: Record<string, any>, filtered?: string[] }} Source
 */

/** The file name of a source. @param {Source} s */
export const fileOf = (s) => (s.module ? 'main.svelte.js' : 'main.svelte');

/** The options object for the model. @param {Source} s */
function object(s) {
	const file = fileOf(s);
	const props = Object.entries({ generate: 'client', dev: false, filename: file, ...s.options }).map(([key, v]) => ({ key, value: { value: optValue(v, file) } }));
	if (s.filtered) props.push({ key: 'warningFilter', value: /** @type {any} */ ({ codes: { list: s.filtered.map((code) => ({ code, result: optValue(false, file) })), otherwise: optValue(true, file) } }) });
	return { object: props };
}

/**
 * Syntax trees without the parentheses that the parser keeps in the default values of snippet parameters: the
 * syntax tree of `(a) = 1` is that of `a = 1` (sec-annex-d-static-es).
 * @param {any} v @returns {any}
 */
function unparenthesized(v) {
	if (Array.isArray(v)) return v.map(unparenthesized);
	if (!v || typeof v !== 'object') return v;
	if (v.node?.type === 'ParenthesizedExpression') return unparenthesized(v.node.kids[0]);
	return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, unparenthesized(x)]));
}

/** The primitive value of a literal as `SvelteStyle.JsPrim`. @param {any} n */
const primitive = (n) => (n.bigint ? { big: { s: n.bigint } } : n.value === null && !n.regex ? 'null' : typeof n.value === 'boolean' ? { bool: { b: n.value } } : typeof n.value === 'number' ? { num: { s: String(n.value) } } : { str: { s: String(n.value) } });

/** The form of an expression as `SvelteStyle.GExprJ` (sec-possibleattributevalues). @param {any} n @returns {any} */
function form(n) {
	switch (n?.type) {
		case 'TSAsExpression':
		case 'TSSatisfiesExpression':
		case 'TSNonNullExpression':
		case 'TSTypeAssertion':
		case 'TSInstantiationExpression':
			return form(n.expression);
		case 'Literal':
			return { lit: { v: primitive(n) } };
		case 'ConditionalExpression':
			return { cond: { a: form(n.consequent), b: form(n.alternate) } };
		case 'LogicalExpression':
			return { [{ '&&': 'and_', '||': 'or_', '??': 'coalesce' }[/** @type {string} */ (n.operator)] ?? '']: { a: form(n.left), b: form(n.right) } };
		case 'ArrayExpression':
			// a hole is no element
			return { arr: { xs: n.elements.filter(Boolean).map(form) } };
		case 'ObjectExpression':
			return { obj: { keys: n.properties.every((/** @type {any} */ p) => p.type === 'Property' && !p.computed && ['Identifier', 'Literal'].includes(p.key.type)) ? n.properties.map((/** @type {any} */ p) => String(p.key.name ?? p.key.value)) : null } };
		default:
			return 'other';
	}
}

/**
 * The forms of the expressions in the attributes of a component, by their position. Of each expression only its text
 * is read; what the identifiers refer to is decided by the model.
 * @param {any} component the abstract syntax of the Lean front end
 * @param {boolean} ts
 */
function forms(component, ts) {
	/** @type {Map<string, any>} */
	const out = new Map();
	const visit = (/** @type {any} */ v, /** @type {boolean} */ inside) => {
		if (Array.isArray(v)) v.forEach((x) => visit(x, inside));
		else if (v && typeof v === 'object') {
			if (inside && v.kind === 'expression' && typeof v.text === 'string') {
				const node = /** @type {any} */ (parse(`<script${ts ? ' lang="ts"' : ''}></script>{(${v.text}\n)}`, { modern: true }).fragment.nodes.at(-1));
				out.set(`${v.span.start}:${v.span.stop}`, { span: v.span, form: form(node.expression) });
			} else for (const [k, x] of Object.entries(v)) visit(x, k === 'attributes' || (inside && k !== 'children'));
		}
	};
	visit(component.fragment, false);
	return [...out.values()].filter((x) => x.form !== 'other');
}

/** The comments, nodes and literals of a module: those of a module script with the same text. @param {string} source */
function moduleFacts(source) {
	const before = '<script module>';
	const shift = (/** @type {any} */ v) => {
		if (Array.isArray(v)) return v.map(shift);
		if (!v || typeof v !== 'object') return v;
		if (typeof v.start === 'number') return { start: v.start - before.length, stop: v.stop - before.length };
		return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, shift(x)]));
	};
	return shift(jsFacts(`${before}${source}</script>`));
}

/**
 * The jobs for the sources, or for each an `Error`.
 * @param {Source[]} sources
 * @returns {Promise<any[]>}
 */
export async function jobs(sources) {
	/** @type {any[]} */
	const out = sources.map(() => null);
	/** @type {Array<{ k: number, conv: any, item: any }>} */
	const comps = [];
	for (const [k, s] of sources.entries()) {
		try {
			if (s.module) out[k] = { ...(await moduleInput(s.source)), source: s.source, side: await moduleSideTable(s.source), js: moduleFacts(s.source), object: object(s) };
			else {
				const conv = convert(s.source, s.options ?? {});
				const item = astItem(s.source, { fragments: conv.syntax.fragments });
				comps.push({ k, conv, item: { ...item, declarations: declarations(s.source, item) } });
			}
		} catch (e) {
			out[k] = e;
		}
	}
	const asts = comps.length ? await runAst(comps.map((c) => c.item), { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } }) : [];
	comps.forEach(({ k, conv }, n) => {
		const s = sources[k];
		try {
			if (!asts[n].ok) throw new Error(`the model does not parse the source text: ${JSON.stringify(asts[n].error)}`);
			const component = asts[n].component;
			const sheets = component.styles.map((/** @type {any} */ x) => x.sheet);
			const input = codesInput({ ...conv, component, ...rekey(component, conv.syntax, conv.static) }, s.source, {}, { filename: fileOf(s), warnings: [] });
			// the style sheets of the Lean front end, not those of the reference parser
			input.component.styles.forEach((/** @type {any} */ x, /** @type {number} */ i) => (x.sheet = sheets[i]));
			const { text } = a11yExtras(input.component, {}, []);
			out[k] = { ...input, es: unparenthesized(extInput(input, s.source).es), text, side: sideTable(s.source), js: jsFacts(s.source), object: object(s), ...(component.styles.length ? { forms: forms(component, component.ts) } : {}) };
		} catch (e) {
			out[k] = e;
		}
	});
	return out;
}
