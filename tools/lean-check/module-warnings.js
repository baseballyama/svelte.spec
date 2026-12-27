/**
 * The warnings of Svelte modules with `svelte-ignore` comments or bidirectional control characters
 * (sec-svelte-ignore, text.warning.bidi-js), as `check-ignores` gives them for components:
 * `check-module`, `check-module-runes` and `check-module-unified` read only the syntax tree, so they
 * report a warning that a comment suppresses and none about a comment or a literal. For these source
 * texts the warnings are those of `svelte-model pkg-00-front-13`
 * (formal/lean/SvelteElements/Pkg00Front13Command.lean), which gives all warnings of a compilation;
 * the errors stay those of the command under test.
 */
import { jobs } from '../lean-packages/lib/00-front-13-jobs.js';
import { run } from './unified-run.js';

/** @param {string} source */
const concerned = (source) => /svelte-ignore|[\u202a-\u202e\u2066-\u2069]/.test(source);

/**
 * Replaces the warnings in `out.diagnostics` of the rows concerned that have no error. The warnings are those
 * before the option `warningFilter`, which the caller applies.
 * @param {Array<{ source: string, out?: any }>} rows
 */
export async function decideModuleWarnings(rows) {
	const list = rows.filter((r) => r.out && !r.out.error && concerned(r.source) && !(r.out.diagnostics ?? []).some((/** @type {any} */ d) => d.severity === 'error'));
	const inputs = await jobs(list.map((r) => ({ source: r.source, module: true })));
	for (const j of inputs) if (j instanceof Error) throw j;
	const outs = list.length ? run('pkg-00-front-13', inputs.map((j) => ({ once: false, jobs: [j] }))) : [];
	outs.forEach((/** @type {any} */ o, /** @type {number} */ k) => {
		if (o.error || o[0]?.result !== 'accepted') throw new Error(`pkg-00-front-13: ${JSON.stringify(o).slice(0, 300)}`);
		list[k].out.diagnostics = o[0].warnings.map((/** @type {any} */ w) => ({ ...w, severity: 'warning' }));
	});
}
