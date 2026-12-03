import './match-media.js';
export * from 'svelte/reactivity/window';

/** An effect that records each value of read(). */
export function watch(read) {
	const seen = [];
	const stop = $effect.root(() => {
		$effect(() => {
			seen.push(read());
		});
	});
	return { seen, stop };
}
