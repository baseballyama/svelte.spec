import { toStore } from 'svelte/store';

/** toStore(get) called in the first run of an effect P (`$effect` in `$effect.root`); P re-runs
 *  when `tick` changes; get reads `s` and logs each call. */
export function make(g0, log) {
	let s = $state(g0);
	let tick = $state(0);
	/** @type {any} */
	let store;
	const destroy = $effect.root(() => {
		$effect(() => {
			tick;
			if (!store) {
				store = toStore(() => {
					log.push('get');
					return s;
				});
			}
		});
	});
	return { store: () => store, write: (v) => (s = v), rerun: () => tick++, destroy };
}
