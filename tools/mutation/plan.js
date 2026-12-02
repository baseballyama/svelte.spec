/**
 * Lists the tests of a slot with the properties the scheduler needs, like tests/harness/run.js
 * does before it starts its workers.
 *
 *   node tools/mutation/plan.js <slot dir> <out.json>   -> [{ id, dev, async, timeout }]
 */
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const slot = path.resolve(process.argv[2]);
const tests_root = path.join(slot, 'tests');
const suite = path.join(tests_root, 'suite');
const { loadAdapter } = await import(pathToFileURL(path.join(tests_root, 'harness/adapter.js')).href);
const { installHooks, withGraph } = await import(pathToFileURL(path.join(tests_root, 'harness/hooks.js')).href);
const { validateTest } = await import(pathToFileURL(path.join(tests_root, 'harness/api.js')).href);

const { adapter, url } = await loadAdapter(path.join(tests_root, 'adapters/mutant.js'));
installHooks({ adapterUrl: url, packageName: adapter.packageName, dev: false, testsRoot: tests_root });

/** @type {string[]} */
const ids = [];
/** @param {string} rel */
const walk = (rel) => {
	const entries = fs.readdirSync(path.join(suite, rel), { withFileTypes: true });
	if (rel && entries.some((e) => e.isFile() && e.name === 'test.js')) return void ids.push(rel);
	for (const e of entries) if (e.isDirectory() && !e.name.startsWith('.')) walk(rel ? `${rel}/${e.name}` : e.name);
};
walk('');
ids.sort();

const out = [];
for (const id of ids) {
	try {
		const def = (await import(withGraph(pathToFileURL(path.join(suite, id, 'test.js')).href, 'server'))).default;
		if (validateTest(def).length) continue;
		const modes = def.modes?.length ?? 3;
		out.push({
			id,
			dev: !!def.compileOptions?.dev,
			async: !!def.compileOptions?.experimental?.async,
			timeout: (def.timeout ?? 5000) * modes + 15000
		});
	} catch {
		// a test that cannot be loaded fails in the baseline too
	}
}
fs.writeFileSync(process.argv[3], JSON.stringify(out));
process.exit(0);
