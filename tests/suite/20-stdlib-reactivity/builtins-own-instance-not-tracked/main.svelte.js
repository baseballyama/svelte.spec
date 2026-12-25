import { SvelteMap, SvelteSet } from 'svelte/reactivity';

/** An effect that creates a map and gets a set from a method, reads both, and exposes them */
export function run(log) {
	const base = new SvelteSet([1]);
	const own = {};
	const stop = $effect.root(() => {
		$effect(() => {
			own.map = new SvelteMap();
			own.set = base.union(new Set([2]));
			log.push(own.map.getOrInsert('k', 'v') + own.set.isSupersetOf(new Set([1, 2])) + own.set.union(new Set()).size);
		});
	});
	return { base, own, stop };
}
