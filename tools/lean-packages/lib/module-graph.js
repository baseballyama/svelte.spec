/**
 * The export and class structure of source modules of the reference (node_modules/svelte/src), read
 * with acorn, in the form in which `svelte-model motion-library` prints the module graph of
 * SvelteStdlib/Pkg21StdlibMotion02Modules.lean. The generator 21-stdlib-motion-02.js compares the
 * two, so the Lean transcription cannot drift.
 *
 * An entry of a module is
 *   ['fn', name]                       export function name
 *   ['cls', name, null | [mod, name]]  export class name, and the module binding it extends (null: a global or nothing)
 *   ['new', name, mod, cls, args]      export const name = new cls(...args), cls imported from mod, args String literals
 *   ['val', name]                      any other exported binding
 *   ['from', name, mod, imported]      export { imported as name } from mod
 *   ['star', mod]                      export * from mod
 * where mod is a path below src, or a bare specifier.
 */
import fs from 'node:fs';
import path from 'node:path';
import { parse } from 'acorn';

/** @param {string} src the directory src @param {string} file a path below src */
export function entries(src, file) {
	const resolve = (/** @type {string} */ s) => (s.startsWith('.') ? path.posix.join(path.posix.dirname(file), s) : s);
	const ast = /** @type {any} */ (parse(fs.readFileSync(path.join(src, file), 'utf8'), { ecmaVersion: 'latest', sourceType: 'module' }));
	/** @type {Map<string, [string, string]>} */
	const imports = new Map();
	for (const n of ast.body)
		if (n.type === 'ImportDeclaration')
			for (const s of n.specifiers) if (s.type === 'ImportSpecifier') imports.set(s.local.name, [resolve(n.source.value), s.imported.name]);
	/** @type {any[]} */
	const out = [];
	for (const n of ast.body) {
		if (n.type === 'ExportAllDeclaration') {
			if (n.exported) throw new Error(`${file}: unsupported export * as`);
			out.push(['star', resolve(n.source.value)]);
		} else if (n.type === 'ExportDefaultDeclaration') throw new Error(`${file}: unsupported default export`);
		else if (n.type === 'ExportNamedDeclaration') {
			const d = n.declaration;
			if (!d) {
				if (!n.source) throw new Error(`${file}: unsupported export list`);
				for (const s of n.specifiers) out.push(['from', s.exported.name, resolve(n.source.value), s.local.name]);
			} else if (d.type === 'FunctionDeclaration') out.push(['fn', d.id.name]);
			else if (d.type === 'ClassDeclaration') {
				if (d.superClass && d.superClass.type !== 'Identifier') throw new Error(`${file}: unsupported superclass`);
				out.push(['cls', d.id.name, (d.superClass && imports.get(d.superClass.name)) ?? null]);
			} else
				for (const v of d.declarations) {
					const i = v.init;
					const c = i?.type === 'NewExpression' && imports.get(i.callee.name);
					out.push(c ? ['new', v.id.name, ...c, i.arguments.map((/** @type {any} */ a) => {
						if (typeof a.value !== 'string') throw new Error(`${file}: unsupported argument`);
						return a.value;
					})] : ['val', v.id.name]);
				}
		}
	}
	return out;
}
