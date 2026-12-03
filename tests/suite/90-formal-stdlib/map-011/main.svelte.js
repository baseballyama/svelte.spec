export * from 'svelte/reactivity';

/**
 * Runs `fn` in a user effect inside a new effect root and pushes each result to `log`.
 * @param {any[]} log
 * @param {() => any} fn
 */
export function watch(log, fn) {
	return $effect.root(() => {
		$effect(() => {
			log.push(fn());
		});
	});
}
