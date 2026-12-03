import { toStore } from 'svelte/store';

/** A source read by get, and toStore(get); get logs each call. */
export function make(g0, log) {
	let s = $state(g0);
	const store = toStore(() => {
		log.push('get');
		return s;
	});
	return { store, write: (v) => (s = v) };
}
