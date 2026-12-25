import { untrack } from 'svelte';
import { createSubscriber } from 'svelte/reactivity';

export function run(log) {
	let external = 0;
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});
	const d = $derived.by(() => {
		subscribe();
		const value = external;
		if (value === 0) {
			external = 1;
			untrack(() => update());
		}
		return value;
	});
	const stop = $effect.root(() => {
		$effect(() => {
			log.push(d);
		});
	});
	return { stop, update: () => update() };
}
