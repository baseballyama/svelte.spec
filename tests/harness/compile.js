/**
 * Compiles the files of a test directory into tests/.output/<test>/<prod|dev>/<client|server>/.
 *
 * - `*.svelte`               -> adapter.compile, written under the same file name
 * - `*.svelte.js`            -> adapter.compileModule, same file name
 * - `*.svelte.ts`            -> TypeScript stripped (node:module stripTypeScriptTypes, 'strip'
 *                               mode: erasable syntax only, no enums/namespaces/parameter
 *                               properties), then adapter.compileModule, same file name
 * - `test.js` at the root    -> not copied
 * - anything else            -> copied verbatim (plain `.ts` files are left to Node's own type
 *                               stripping, so only erasable TypeScript syntax works there)
 *
 * Output is reused when the hash of all inputs (sources, options, adapter identity) is unchanged.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import module from 'node:module';

const HARNESS_COMPILE_VERSION = '1';

/**
 * Compile-option warnings whose repetition is implementation-defined (Annex E, 01-source-text), and their options.
 * What a compilation with such an option reports depends on the earlier ones, so its output is not reused.
 */
export const ONCE_PER_PROCESS = new Map([
	['options_deprecated_accessors', 'accessors'],
	['options_deprecated_immutable', 'immutable'],
	['options_removed_loop_guard_timeout', 'loopGuardTimeout'],
	['options_removed_enable_sourcemap', 'enableSourcemap'],
	['options_removed_hydratable', 'hydratable'],
	['options_renamed_ssr_dom', 'generate']
]);

/**
 * @param {string} dir
 * @returns {string[]} relative file paths
 */
export function listFiles(dir) {
	/** @type {string[]} */
	const out = [];
	/** @param {string} sub */
	const walk = (sub) => {
		for (const entry of fs.readdirSync(path.join(dir, sub), { withFileTypes: true })) {
			const rel = sub ? `${sub}/${entry.name}` : entry.name;
			if (entry.name.startsWith('.')) continue;
			if (entry.isDirectory()) walk(rel);
			else if (entry.isFile() && rel !== 'test.js') out.push(rel);
		}
	};
	walk('');
	return out.sort();
}

/**
 * @param {string} file
 * @returns {'component' | 'module' | 'module-ts' | 'copy'}
 */
export function fileKind(file) {
	if (file.endsWith('.svelte')) return 'component';
	if (file.endsWith('.svelte.js')) return 'module';
	if (file.endsWith('.svelte.ts')) return 'module-ts';
	return 'copy';
}

/**
 * @param {string} source
 * @param {string} filename
 */
export function stripTypes(source, filename) {
	const emit = process.emitWarning;
	process.emitWarning = () => {}; // silence the ExperimentalWarning
	try {
		return module.stripTypeScriptTypes(source, { mode: 'strip', sourceUrl: filename });
	} finally {
		process.emitWarning = emit;
	}
}

/**
 * Compiles one source file in memory.
 * @param {import('./adapter.js').Adapter} adapter
 * @param {string} abs absolute file name
 * @param {string} source
 * @param {'client' | 'server'} generate
 * @param {boolean} dev
 * @param {Record<string, any>} compileOptions
 * @returns {Promise<import('./adapter.js').CompileResult>}
 */
export async function compileFile(adapter, abs, source, generate, dev, compileOptions) {
	const kind = fileKind(abs);
	if (kind === 'component') {
		return adapter.compile(source, { ...compileOptions, filename: abs, generate, dev });
	}
	/** @type {Record<string, any>} */
	const module_options = { filename: abs, generate, dev };
	if (compileOptions.experimental) module_options.experimental = compileOptions.experimental;
	if (compileOptions.rootDir) module_options.rootDir = compileOptions.rootDir;
	const code = kind === 'module-ts' ? stripTypes(source, abs) : source;
	return adapter.compileModule(code, module_options);
}

/**
 * @typedef {object} CompiledDir
 * @property {Record<'client' | 'server', string>} dirs output directory per target
 * @property {Record<'client' | 'server', Array<{ file: string, code: string }>>} warnings
 * @property {Record<'client' | 'server', string>} css concatenated CSS per target
 * @property {boolean} cached
 */

/**
 * @param {object} options
 * @param {import('./adapter.js').Adapter} options.adapter
 * @param {string} options.adapterKey identity of the adapter for cache invalidation
 * @param {string} options.dir absolute test directory
 * @param {string} options.outDir absolute output directory for this test and dev flag
 * @param {boolean} options.dev
 * @param {Record<string, any>} options.compileOptions
 * @param {Array<'client' | 'server'>} options.targets
 * @returns {Promise<CompiledDir>}
 */
export async function compileDir({ adapter, adapterKey, dir, outDir, dev, compileOptions, targets }) {
	const files = listFiles(dir);
	const sources = files.map((f) => fs.readFileSync(path.join(dir, f), 'utf-8'));

	const hash = crypto.createHash('sha1');
	hash.update(HARNESS_COMPILE_VERSION + '\0' + adapterKey + '\0' + JSON.stringify(compileOptions));
	hash.update('\0' + String(dev) + '\0' + targets.join(','));
	files.forEach((f, i) => hash.update('\0' + f + '\0' + sources[i]));
	const digest = hash.digest('hex');

	const reusable = ![...ONCE_PER_PROCESS.values()].some((option) => option in compileOptions);
	const stamp_file = path.join(outDir, '.stamp.json');
	/** @type {CompiledDir['dirs']} */
	const dirs = { client: path.join(outDir, 'client'), server: path.join(outDir, 'server') };

	try {
		const stamp = JSON.parse(fs.readFileSync(stamp_file, 'utf-8'));
		if (reusable && stamp.hash === digest) {
			return { dirs, warnings: stamp.warnings, css: stamp.css, cached: true };
		}
	} catch {
		// no usable stamp
	}

	fs.rmSync(outDir, { recursive: true, force: true });

	/** @type {CompiledDir['warnings']} */
	const warnings = { client: [], server: [] };
	/** @type {CompiledDir['css']} */
	const css = { client: '', server: '' };

	for (const target of targets) {
		for (let i = 0; i < files.length; i++) {
			const file = files[i];
			const abs = path.join(dir, file);
			const out = path.join(dirs[target], file);
			fs.mkdirSync(path.dirname(out), { recursive: true });

			if (fileKind(file) === 'copy') {
				fs.writeFileSync(out, sources[i]);
				continue;
			}

			let result;
			try {
				result = await compileFile(adapter, abs, sources[i], target, dev, compileOptions);
			} catch (error) {
				const code = adapter.errorCode(error);
				const e = new Error(
					`Failed to compile ${file} (${target})${code ? ` [${code}]` : ''}: ${
						/** @type {any} */ (error)?.message ?? error
					}`
				);
				/** @type {any} */ (e).compileError = error;
				throw e;
			}
			fs.writeFileSync(out, result.js);
			for (const w of result.warnings) warnings[target].push({ file, code: w.code });
			if (result.css) css[target] += result.css + '\n';
		}
	}

	fs.writeFileSync(stamp_file, JSON.stringify({ hash: digest, warnings, css }));
	return { dirs, warnings, css, cached: false };
}
