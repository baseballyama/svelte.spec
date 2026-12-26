/**
 * The export structure of the source modules that the public modules of the reference consist of
 * (node_modules/svelte/src), read with acorn, and the `exports` of the package, in the form in which
 * `svelte-model runtime-exports` prints those of SvelteStdlib/Pkg00Front10.lean. The generator
 * 00-front-10.js compares the two, so the Lean transcription cannot drift.
 *
 * An entry of a module is
 *   ['loc', name, local, kind]      an export of the local binding `local`; kind is 'fn' (a function
 *                                   declaration, or a constant that is a function), 'cls' (a class),
 *                                   'obj' (a constant that is `new C(...)`), 'host:X' (a constant that is
 *                                   `globalThis.X`) or 'val' (anything else)
 *   ['from', name, mod, imported]   export { imported as name } from mod, or the same through an import
 *   ['star', mod]                   export * from mod
 * where mod is a path below src.
 */
import fs from 'node:fs';
import path from 'node:path';
import { parse } from 'acorn';

/** @param {any} init the initializer of a declaration */
function kindOf(init) {
	if (init?.type === 'ArrowFunctionExpression' || init?.type === 'FunctionExpression') return 'fn';
	if (init?.type === 'ClassExpression') return 'cls';
	if (init?.type === 'MemberExpression' && init.object.name === 'globalThis' && !init.computed) return `host:${init.property.name}`;
	return init?.type === 'NewExpression' ? 'obj' : 'val';
}

/** @param {string} src the directory src @param {string} file a path below src @returns {any[]} */
function entries(src, file) {
	const resolve = (/** @type {string} */ s) => {
		if (!s.startsWith('.')) throw new Error(`${file}: unsupported re-export from ${s}`);
		return path.posix.join(path.posix.dirname(file), s);
	};
	const ast = /** @type {any} */ (parse(fs.readFileSync(path.join(src, file), 'utf8'), { ecmaVersion: 'latest', sourceType: 'module' }));
	/** @type {Map<string, [string, string]>} the imported bindings: specifier and imported name */
	const imports = new Map();
	/** @type {Map<string, string>} the kinds of the top-level bindings */
	const kinds = new Map();
	const declare = (/** @type {any} */ d) => {
		if (d.type === 'FunctionDeclaration') kinds.set(d.id.name, 'fn');
		else if (d.type === 'ClassDeclaration') kinds.set(d.id.name, 'cls');
		else if (d.type === 'VariableDeclaration')
			for (const v of d.declarations) if (v.id.type === 'Identifier') kinds.set(v.id.name, d.kind === 'const' ? kindOf(v.init) : 'val');
	};
	for (const n of ast.body) {
		if (n.type === 'ImportDeclaration') {
			for (const s of n.specifiers) if (s.type === 'ImportSpecifier') imports.set(s.local.name, [n.source.value, s.imported.name]);
		} else declare(n.declaration ?? n);
	}
	/** @type {any[]} */
	const out = [];
	for (const n of ast.body) {
		if (n.type === 'ExportDefaultDeclaration' || (n.type === 'ExportAllDeclaration' && n.exported)) throw new Error(`${file}: unsupported export`);
		if (n.type === 'ExportAllDeclaration') out.push(['star', resolve(n.source.value)]);
		if (n.type !== 'ExportNamedDeclaration') continue;
		if (n.declaration) {
			const names = n.declaration.id ? [n.declaration.id.name] : n.declaration.declarations.map((/** @type {any} */ v) => v.id.name);
			for (const x of names) out.push(['loc', x, x, kinds.get(x)]);
		}
		for (const s of n.specifiers) {
			const i = imports.get(s.local.name);
			if (n.source) out.push(['from', s.exported.name, resolve(n.source.value), s.local.name]);
			else if (i) out.push(['from', s.exported.name, resolve(i[0]), i[1]]); // ECMA-262, ParseModule: an indirect export
			else out.push(['loc', s.exported.name, s.local.name, kinds.get(s.local.name)]);
		}
	}
	return out;
}

/**
 * The modules reached from a list of files by re-exports, breadth first.
 * @param {string} src @param {string[]} files @returns {[string, any[]][]}
 */
export function graph(src, files) {
	const queue = [...new Set(files)];
	/** @type {[string, any[]][]} */
	const out = [];
	for (const file of queue) {
		const es = entries(src, file);
		out.push([file, es]);
		for (const e of es) {
			const m = e[0] === 'from' ? e[2] : e[0] === 'star' ? e[1] : null;
			if (m && !queue.includes(m)) queue.push(m);
		}
	}
	return out;
}

/**
 * The conditional `exports` of the package for some specifiers: the conditions in order, with the
 * path below src (the file of `types` is not below src, and is given as it is).
 * @param {string} src @param {string[]} specifiers @returns {[string, [string, string][]][]}
 */
export function packageExports(src, specifiers) {
	const all = JSON.parse(fs.readFileSync(path.join(src, '../package.json'), 'utf8')).exports;
	return specifiers.map((s) => {
		const e = all[s.replace('svelte', '.')];
		if (!e) throw new Error(`the package has no ${s}`);
		return [s, Object.entries(e).map(([c, f]) => [c, /** @type {string} */ (f).replace('./src/', '')])];
	});
}
