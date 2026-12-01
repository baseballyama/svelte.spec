// Recording the trace of one run (Annex D.2, spec/93-annex-d-formal/02-model.md, "The trace"). Used for the model (in
// the tester's process) and for the reference (in a child process, reference-process.js).

let uncaught = null;

/** Where an exception that nothing catches goes: the trace of the run in progress, if any */
export function reportUncaught(error) {
	if (uncaught !== null) uncaught(error);
	else throw error;
}

/** A TypeError of the reference whose stack goes through the operation named, so that traces name its place */
const CRASH_SITE = 'schedule_possible_effect_self_invalidation';

export const errorText = (error) =>
	error instanceof TypeError && String(error.stack).includes(CRASH_SITE)
		? `error TypeError in ${CRASH_SITE}`
		: `error ${error?.code ?? /svelte\.dev\/e\/(\w+)/.exec(String(error?.message))?.[1] ?? error?.constructor?.name ?? 'unknown'}`;

/** Wait for every pending microtask (and the microtask flushes they cause) to run. */
const settle = () => new Promise((resolve) => setTimeout(resolve, 0));

/** A program that does not stop by itself is cut off: what it does after this many events is not recorded. */
export const TRACE_LIMIT = 100000;

export async function runTrace(start) {
	const trace = [];
	const record = (x) => {
		if (trace.length < TRACE_LIMIT) trace.push(x);
		else if (trace.length === TRACE_LIMIT) trace.push('trace limit');
	};
	const log = (x) => {
		record(String(x));
		if (trace.length > TRACE_LIMIT) throw new Error('trace limit');
	};
	uncaught = (error) => record(`uncaught ${errorText(error).slice(6)}`);
	// runtime warnings are observable (their codes are normative): record them in the trace
	const warn = console.warn;
	console.warn = (...args) => {
		const text = args.map(String).join(' ');
		record(`warn ${/svelte\.dev\/e\/(\w+)/.exec(text)?.[1] ?? text}`);
	};
	try {
		await start(log);
	} catch (error) {
		record(errorText(error));
	}
	await settle();
	console.warn = warn;
	uncaught = null;
	return trace;
}

/** Whether a trace was cut off at the limit */
export const isCutOff = (trace) => trace.length > TRACE_LIMIT;

/** The index of the first difference of two traces, or -1 if they are equal */
export function firstDifference(a, b) {
	const n = Math.max(a.length, b.length);
	for (let i = 0; i < n; i++) if (a[i] !== b[i]) return i;
	return -1;
}
