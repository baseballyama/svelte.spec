// Loads the reference implementation and the exact acorn / acorn-typescript
// module instances it uses (resolved from the pinned `svelte` package, not from
// this repository's own dependencies), so external nonterminals behave exactly
// like the reference parser.

import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
import { pathToFileURL } from 'node:url';

const require = createRequire(import.meta.url);
const sveltePkgJson = fs.realpathSync(require.resolve('svelte/package.json'));
const svelteRequire = createRequire(sveltePkgJson);

/**
 * Locate a dependency's package.json the way Node resolves bare specifiers from
 * the svelte package (walk up through node_modules directories).
 * @param {string} name
 */
function findPackageJson(name) {
	let dir = path.dirname(sveltePkgJson);
	while (true) {
		const candidate = path.join(dir, 'node_modules', name, 'package.json');
		if (fs.existsSync(candidate)) return fs.realpathSync(candidate);
		const parent = path.dirname(dir);
		if (parent === dir) break;
		dir = parent;
	}
	// fall back to require resolution of the main entry
	let d = path.dirname(svelteRequire.resolve(name));
	while (!fs.existsSync(path.join(d, 'package.json'))) d = path.dirname(d);
	return path.join(d, 'package.json');
}

/** @param {string} name */
function esmEntry(name) {
	const pkgJson = findPackageJson(name);
	const pkg = JSON.parse(fs.readFileSync(pkgJson, 'utf8'));
	const dir = path.dirname(pkgJson);
	let entry = pkg.module;
	if (!entry) {
		const dot = pkg.exports?.['.'];
		const first = Array.isArray(dot) ? dot[0] : dot;
		entry = typeof first === 'string' ? first : (first?.import ?? first?.default ?? pkg.main);
	}
	return { url: pathToFileURL(fs.realpathSync(path.join(dir, entry))).href, version: pkg.version };
}

const acornEntry = esmEntry('acorn');
const tsEntry = esmEntry('@sveltejs/acorn-typescript');

/** @type {typeof import('acorn')} */
export const acorn = await import(acornEntry.url);
/** @type {any} */
const tsModule = await import(tsEntry.url);

export const JSParser = acorn.Parser;
export const TSParser = /** @type {typeof acorn.Parser} */ (JSParser.extend(tsModule.tsPlugin()));

/** @type {typeof import('svelte/compiler')} */
export const compiler = await import('svelte/compiler');

export const versions = {
	svelte: JSON.parse(fs.readFileSync(sveltePkgJson, 'utf8')).version,
	acorn: acornEntry.version,
	acornTypescript: tsEntry.version
};
