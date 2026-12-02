// Running one program under the invariant oracle (oracle.js), against the model or against a runtime that offers the
// operations of the oracle. Shared by oracle-fuzz.js (model) and oracle-process.js (reference runtimes).

import { createOracle } from './oracle.js';
import { reportUncaught, runTrace, isCutOff } from './trace.js';

const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor;

let current = null;

/** Where an exception that nothing catches goes, while a program runs */
export function uncaught(error) {
	current?.escaped(error);
	reportUncaught(error);
}

/** Run the oracle text of a program (oracleText) against the operations R0; returns { trace, violations } */
export async function runOracle(R0, text) {
	const fn = new AsyncFunction('R', 'log', text);
	let oracle = null;
	let completed = false;
	const trace = await runTrace(async (log) => {
		oracle = current = createOracle(R0, log);
		await fn(oracle.R, oracle.log);
		completed = true;
		oracle.finish();
	});
	current = null;
	const violations = oracle?.violations ?? [];
	if (isCutOff(trace)) violations.push({ inv: 'INV-E', sub: 'cut-off', key: 'INV-E:cut-off', detail: 'trace limit reached' });
	return { trace, violations, completed };
}
