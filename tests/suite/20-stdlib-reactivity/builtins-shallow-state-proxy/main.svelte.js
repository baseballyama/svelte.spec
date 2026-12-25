import { SvelteMap, SvelteSet } from 'svelte/reactivity';

/** Collections that hold one state proxy, and effects that read it through them */
export function run(log) {
	const proxy = $state({ count: 0 });
	const map = new SvelteMap([['a', proxy]]);
	const set = new SvelteSet([proxy]);
	const stop = $effect.root(() => {
		$effect(() => {
			log.push('map ' + map.get('a').count);
		});
		$effect(() => {
			log.push('set ' + [...set][0].count);
		});
	});
	return { proxy, map, set, stop };
}
