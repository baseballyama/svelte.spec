// Runs compiled programs against the reference runtime and prints their traces (internal, spawned by fuzz.js):
//
//   node --conditions=browser reference-process.js
//
// Standard input is JSON { jobs, shared }: a job is { code, interventions }, the text of a compiled module and the ids of
// the interventions (interventions.js) that are applied to the source text of the runtime. Standard output has one JSON
// { trace, leaked } per line, in the order of the jobs.
//
// The runtime keeps its state in module-level variables, so every job gets an instance of its own of every module of the
// `svelte` package (a query is added to the URLs). With `shared`, all jobs run against one instance.

import { readFileSync } from 'node:fs';
import { registerHooks } from 'node:module';
import { fileURLToPath } from 'node:url';
import { interventions } from './interventions.js';
import { reportUncaught, runTrace } from './trace.js';

const internalUrl = import.meta.resolve('svelte/internal/client');
const svelteUrl = import.meta.resolve('svelte');
const base = new URL('./', internalUrl).href;
const root = new URL('../../', base).href;

/** The text of the modules of the package, by URL */
const sources = new Map();
/** The patches of an instance, by the query of its URLs */
const instances = new Map();

registerHooks({
	resolve(specifier, context, nextResolve) {
		const result = nextResolve(specifier, context);
		const query = /\?instance=\d+$/.exec(context.parentURL ?? '');
		if (query !== null && result.url.startsWith(root)) return { ...result, url: result.url + query[0] };
		return result;
	},
	load(url, context, nextLoad) {
		const query = /\?instance=\d+$/.exec(url);
		if (query === null) return nextLoad(url, context);
		const file = url.slice(0, query.index);
		if (!sources.has(file)) sources.set(file, readFileSync(fileURLToPath(file), 'utf8'));
		let source = sources.get(file);
		for (const p of instances.get(query[0])) {
			if (base + p.file !== file) continue;
			// the text must occur exactly once: another version of the runtime needs a reviewed intervention
			if (source.split(p.find).length !== 2) throw new Error(`intervention on ${p.file} does not apply: ${p.find}`);
			source = source.replace(p.find, () => p.replace);
		}
		return { format: 'module', source, shortCircuit: true };
	}
});

function createInstance(names) {
	const query = `?instance=${instances.size + 1}`;
	const patches = names.flatMap((name) => {
		const intervention = interventions.find((x) => x.id === name);
		if (intervention === undefined) throw new Error(`unknown intervention ${name}`);
		return intervention.patches;
	});
	instances.set(query, patches);
	return query;
}

process.on('uncaughtException', (error) => reportUncaught(error));

/** The module-level state of the runtime that a finished program should have left as it was */
function leakedState(batch, runtime) {
	const leaked = [];
	let batches = 0;
	for (let b = batch.first_batch; b !== null; b = b.next) batches++;
	if (batches > 0) leaked.push(`linked batches: ${batches}`);
	for (const name of ['current_batch', 'processing_batch', 'view_batch', 'batch_values', 'teardown_context', 'collected_effects', 'legacy_updates', 'eager_block_effects']) {
		if (batch[name] !== null) leaked.push(name);
	}
	if (batch.is_flushing_sync) leaked.push('is_flushing_sync');
	for (const name of ['active_reaction', 'active_effect', 'current_sources', 'new_deps', 'untracked_writes']) {
		if (runtime[name] !== null) leaked.push(name);
	}
	for (const name of ['untracking', 'is_destroying_effect']) if (runtime[name]) leaked.push(name);
	return leaked;
}

const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const { jobs, shared } = JSON.parse(Buffer.concat(chunks).toString());
let query = null;
for (const { code, interventions: names } of jobs) {
	if (query === null || !shared) query = createInstance(names);
	const js = code
		.replace(/from 'svelte\/internal\/client'/g, `from '${internalUrl}${query}'`)
		.replace(/from 'svelte'/g, `from '${svelteUrl}${query}'`);
	const module = await import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'));
	const batch = await import(base + 'reactivity/batch.js' + query);
	const runtime = await import(base + 'runtime.js' + query);
	const trace = await runTrace((log) => module.run(log));
	process.stdout.write(JSON.stringify({ trace, leaked: leakedState(batch, runtime) }) + '\n');
}
process.stdout.write('', () => process.exit(0));
