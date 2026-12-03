/**
 * Creates `$state(init)`.
 * @param {any} init
 */
export function make(init) {
	const p = $state(init);
	return p;
}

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

/** @param {any} v */
export function snap(v) {
	return $state.snapshot(v);
}
