import { defineTest } from '#harness';
import { spawnSync } from 'node:child_process';

/**
 * Calls `fn(svelte)` in a fresh Node process, where `svelte` is the `svelte` module of the
 * implementation under test resolved with the given export conditions, and rethrows the error it
 * threw (same name, message and code). A fresh process is needed because async mode is a property
 * of the whole runtime instance, and other tests in this worker may have loaded components compiled
 * with `experimental.async`.
 * @param {string} url a module of the implementation's package, as resolved in this process
 * @param {string[]} conditions
 * @param {string} call the body of `(svelte) => { ... }`
 */
function call_in_fresh_runtime(url, conditions, call) {
	const file = new URL(url);
	file.search = '';
	const script = `
		import { createRequire } from 'node:module';
		import { existsSync, readFileSync } from 'node:fs';
		import { dirname, join } from 'node:path';
		import { fileURLToPath, pathToFileURL } from 'node:url';
		let dir = dirname(fileURLToPath(process.argv[1]));
		let pkg;
		for (;;) {
			const candidate = join(dir, 'package.json');
			if (existsSync(candidate)) {
				const json = JSON.parse(readFileSync(candidate, 'utf-8'));
				if (json.name && json.exports) { pkg = { file: candidate, name: json.name }; break; }
			}
			if (dirname(dir) === dir) throw new Error('package not found');
			dir = dirname(dir);
		}
		const svelte = await import(pathToFileURL(createRequire(pkg.file).resolve(pkg.name)).href);
		try { ((svelte) => { ${call} })(svelte); console.log(JSON.stringify(null)); }
		catch (e) { console.log(JSON.stringify({ name: e.name, message: e.message, code: e.code })); }
	`;
	const child = spawnSync(
		process.execPath,
		[...conditions.map((c) => `--conditions=${c}`), '--input-type=module', '-e', script, file.href],
		{ encoding: 'utf-8' }
	);
	if (child.status !== 0) throw new Error(`child process failed: ${child.stderr}`);
	const result = JSON.parse(child.stdout.trim().split('\n').pop() ?? 'null');
	if (result === null) return;
	const error = new Error(result.message);
	error.name = result.name;
	if (result.code !== undefined) Object.assign(error, { code: result.code });
	throw error;
}

export default defineTest({
	spec: ['diag.experimental_async_required.hydratable'],
	description:
		'hydratable() throws experimental_async_required when the runtime is not in async mode, in the client runtime and in the server runtime (each call runs in a fresh process because async mode is a property of the whole runtime instance)',
	kind: 'runtime',
	runtimeError: 'experimental_async_required',
	test({ module }) {
		call_in_fresh_runtime(module.runtime, ['browser', 'production'], "svelte.hydratable('key', () => 1);");
	},
	testServer({ module }) {
		call_in_fresh_runtime(module.runtime, ['production'], "svelte.hydratable('key', () => 1);");
	}
});
