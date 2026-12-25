/**
 * Run `svelte-model check-mode` (formal/lean/SvelteStatic/Pkg01SourceText01Command.lean) on source
 * texts, for tools/lean-packages/01-source-text-01.js.
 *
 * The abstract syntax comes from `svelte-model ast-int`, the facts about JavaScript from
 * tools/lean-check (convert.js, codes.js, es.js, unified.js), with three corrections:
 *
 * - `rekey`: a fragment of the model can have parentheses and comments around the node of convert.js;
 * - `nestedInits`: the entries for the initializers of `var` declarations inside blocks, which
 *   convert.js does not register (the top-level ones it does);
 * - `eraseAmbient`: `declare` declarations are erased (ts.erase.declarations).
 */
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { convert } from '../../lean-check/convert.js';
import { astItem, runAst, BIN } from '../../lean-syntax/front.js';
import { codesInput } from '../../lean-check/codes.js';
import { extInput } from '../../lean-check/es.js';
import { sideTable, declarations } from '../../lean-check/unified.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../..');

/** White space, comments and the parenthesis `p`. @param {string} p */
const skipped = (p) => new RegExp(`^(?:[\\s${p}]|/\\*[^]*?\\*/|//[^\\n]*(?:\\n|$))*$`);

/** The answers of convert.js for the fragments of the model (the spans of convert.js can leave out
 * parentheses). @param {any} component @param {any} syntax @param {any} stat */
function rekey(component, syntax, stat) {
	const key = (/** @type {any} */ e) => `${e.kind}:${e.span.start}:${e.span.stop}`;
	/** @type {any[]} */
	const found = [];
	const collect = (/** @type {any} */ v) => {
		if (Array.isArray(v)) v.forEach(collect);
		else if (v && typeof v === 'object') {
			if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') found.push(v);
			else Object.values(v).forEach(collect);
		}
	};
	collect(component);
	const extend = (/** @type {any[]} */ list) => {
		const keys = new Set(list.map(key));
		const more = [];
		for (const f of found) {
			if (keys.has(key(f))) continue;
			const text = [...f.text];
			const e = list.find((e) => {
				const [a, b] = [e.span.start - f.span.start, e.span.stop - f.span.start];
				return e.kind === f.kind && a >= 0 && b <= text.length && skipped('(').test(text.slice(0, a).join('')) && skipped(')').test(text.slice(b).join(''));
			});
			if (e) more.push({ ...e, span: f.span });
		}
		return [...list, ...more];
	};
	return { syntax: { ...syntax, fragments: extend(syntax.fragments) }, static: { ...stat, bound: extend(stat.bound) } };
}

/** @param {any} v @param {(v: any) => void} f */
function each(v, f) {
	if (Array.isArray(v)) v.forEach((x) => each(x, f));
	else if (v && typeof v === 'object') {
		f(v);
		Object.values(v).forEach((x) => each(x, f));
	}
}

/** The entries for the initializers of `var` declarations. The entry of an initializer does not
 * depend on its place, so convert.js reads it in a script of its own and the spans are moved.
 * @param {any[]} fragments @param {any[]} es @param {string} source */
function nestedInits(fragments, es, source) {
	const text = [...source];
	const key = (/** @type {any} */ e) => `${e.kind}:${e.span.start}:${e.span.stop}`;
	const have = new Set(fragments.map(key));
	/** @type {any[]} */
	const more = [];
	const [open, close] = ['<script lang="ts">var a = ', ';</script>'];
	for (const g of es)
		if (g.place !== 'template')
			each(g.roots, (v) => {
				if (v.varDecl?.kind !== 'var_') return;
				for (const { declarator } of v.varDecl.decls) {
					const init = declarator?.init[0];
					if (!init) continue;
					const { sp } = /** @type {any} */ (Object.values(init)[0]);
					if (have.has(`expression:${sp.start}:${sp.stop}`)) continue;
					const own = structuredClone(convert(open + text.slice(sp.start, sp.stop).join('') + close, {}).syntax.fragments);
					each(own, (v) => {
						if (typeof v.start === 'number' && typeof v.stop === 'number') {
							v.start += sp.start - open.length;
							v.stop += sp.start - open.length;
						}
					});
					for (const e of own)
						if (e.kind === 'expression' && !have.has(key(e))) {
							have.add(key(e));
							more.push(e);
						}
				}
			});
	return [...fragments, ...more];
}

const AMBIENT = /^(?:export\s+)?declare\s+(?:const|let|var|function|class|abstract|enum|module|namespace|global)\b/;

/** The top-level statements of the scripts and their trees, without `declare` declarations.
 * @param {any} component @param {any[]} es @param {string} source */
function eraseAmbient(component, es, source) {
	const text = [...source];
	const at = (/** @type {any} */ sp) => text.slice(sp.start, sp.stop).join('');
	return {
		component: {
			...component,
			scripts: component.scripts.map((/** @type {any} */ s) => ({
				...s,
				body: s.body.map((/** @type {any} */ it) => {
					const { code } = /** @type {any} */ (Object.values(it)[0]);
					return AMBIENT.test(code.text) ? { typeOnly: { code } } : it;
				})
			}))
		},
		es: es.map((g) => ({
			...g,
			roots: g.roots.map((/** @type {any} */ r) => {
				const { sp } = /** @type {any} */ (Object.values(r)[0]);
				return g.place !== 'template' && AMBIENT.test(at(sp)) ? { leaf: { type: 'EmptyStatement', sp } } : r;
			})
		}))
	};
}

/**
 * The outputs of `check-mode` for source texts, in order.
 * @param {Array<{ name: string, text: string, co: any, filename: string, runes: any }>} rows
 * @returns {Promise<any[]>}
 */
export async function runMode(rows) {
	const conv = rows.map((r) => convert(r.text, r.co));
	const asts = await runAst(
		rows.map((r, k) => {
			const it = astItem(r.text, { fragments: conv[k].syntax.fragments });
			return { ...it, declarations: declarations(r.text, it) };
		}),
		{ command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } }
	);
	const inputs = rows.map((r, k) => {
		if (!asts[k].ok) throw new Error(`${r.name}: the model rejects the source text: ${JSON.stringify(asts[k].error)}`);
		const { component } = asts[k];
		const keyed = rekey(component, conv[k].syntax, conv[k].static);
		const es = extInput({ ...conv[k], ...keyed }, r.text).es;
		keyed.syntax.fragments = nestedInits(keyed.syntax.fragments, es, r.text);
		const base = { ...conv[k], component, ...keyed };
		const input = codesInput(base, r.text, r.co, { filename: r.filename, warnings: [] });
		return { ...input, ...eraseAmbient(component, es, r.text), side: sideTable(r.text), filename: r.filename, runes: r.runes };
	});
	return JSON.parse(execFileSync(BIN, ['check-mode'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 29 }));
}
