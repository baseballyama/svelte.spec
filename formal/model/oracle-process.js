// Runs programs under the invariant oracle against a Svelte runtime (internal, spawned by oracle-fuzz.js):
//
//   NODE_ENV=production node --conditions=browser oracle-process.js
//
// Standard input is JSON { runtime, jobs }: runtime is the absolute path of `src/internal/client/index.js` of a svelte
// package (the pinned one, or a checkout), a job is the oracle text of a program (oracle.js, oracleText). Standard
// output has one JSON { trace, violations } per line. Every job gets an instance of its own of every module under the
// `src` directory of that package (a query is added to the URLs), as in reference-process.js.

import { registerHooks } from 'node:module';
import { readFileSync, realpathSync } from 'node:fs';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { hypotheses } from './interventions.js';
import { runOracle, uncaught } from './oracle-run.js';

const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const { runtime, jobs, interventions = [] } = JSON.parse(Buffer.concat(chunks).toString());

// (the real path: node_modules/svelte is a symbolic link, and modules are resolved to their real paths)
const internalUrl = pathToFileURL(realpathSync(runtime)).href;
const base = new URL('./', internalUrl).href;
const root = new URL('../../', base).href;
// the patches of the hypotheses named (interventions.js), applied to the source text of every instance
const patches = interventions.flatMap((id) => {
	const h = hypotheses.find((x) => x.id === id);
	if (h === undefined) throw new Error(`unknown intervention ${id}`);
	return h.patches;
});

registerHooks({
	resolve(specifier, context, nextResolve) {
		const result = nextResolve(specifier, context);
		const query = /\?instance=\d+$/.exec(context.parentURL ?? '');
		if (query !== null && result.url.startsWith(root)) return { ...result, url: result.url + query[0] };
		return result;
	},
	load(url, context, nextLoad) {
		const query = /\?instance=\d+$/.exec(url);
		if (query === null || patches.length === 0) return nextLoad(url, context);
		const file = url.slice(0, query.index);
		let source = readFileSync(fileURLToPath(file), 'utf8');
		for (const p of patches) {
			if (base + p.file !== file) continue;
			if (source.split(p.find).length !== 2) throw new Error(`intervention on ${p.file} does not apply: ${p.find}`);
			source = source.replace(p.find, () => p.replace);
		}
		return { format: 'module', source, shortCircuit: true };
	}
});

process.on('uncaughtException', (error) => uncaught(error));

let n = 0;
for (const text of jobs) {
	const $ = await import(`${internalUrl}?instance=${++n}`);
	const R0 = {
		state: (v) => $.state(v),
		get: $.get,
		set: (s, v) => $.set(s, v),
		derived: $.derived,
		effect: $.user_effect,
		pre: $.user_pre_effect,
		root: $.effect_root,
		untrack: $.untrack,
		flushSync: $.flush
	};
	const { trace, violations } = await runOracle(R0, text);
	process.stdout.write(JSON.stringify({ trace, violations }) + '\n');
}
process.stdout.write('', () => process.exit(0));
