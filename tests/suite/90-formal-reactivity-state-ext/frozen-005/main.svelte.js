/**
 * Creates `$state(init)`.
 * @param {any} init
 */
export function make(init) {
	const p = $state(init);
	return p;
}

/**
 * Runs `fn` in a user effect inside a new effect root.
 * @param {() => void} fn
 */
export function watch(fn) {
	return $effect.root(() => {
		$effect(() => {
			fn();
		});
	});
}

/** @param {any} v */
export function snap(v) {
	return $state.snapshot(v);
}
