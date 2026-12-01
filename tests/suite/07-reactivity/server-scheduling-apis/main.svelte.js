import { flushSync, tick, settled, untrack, getAbortSignal } from 'svelte';

export async function run() {
	const out = [];
	out.push('flushSync ' + flushSync());
	out.push('untrack ' + untrack(() => 42));
	const t = tick();
	out.push('tick promise ' + (t instanceof Promise) + ' ' + (await t));
	const s = settled();
	out.push('settled promise ' + (s instanceof Promise) + ' ' + (await s));
	const signal = getAbortSignal();
	out.push('signal ' + (signal instanceof AbortSignal) + ' ' + signal.aborted);
	return out;
}
