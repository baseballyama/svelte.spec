import { createSubscriber } from 'svelte/reactivity';

export function run(log) {
	let external = 0;
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});
	return $effect.root(() => {
		$effect(() => {
			subscribe();
			log.push(external);
			if (external === 0) {
				external = 1;
				update();
			}
		});
	});
}
