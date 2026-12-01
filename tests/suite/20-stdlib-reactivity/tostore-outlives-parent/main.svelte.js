export * from 'svelte/store';

/** @param {any} initial */
export function counter(initial) {
	let value = $state(initial);
	return {
		get: () => value,
		set: (/** @type {any} */ v) => (value = v)
	};
}

/**
 * Calls `create` inside a user effect of a new effect root and returns its result
 * together with the function that destroys the root.
 * @param {() => any} create
 * @param {() => void} flush
 */
export function inEffect(create, flush) {
	let result;
	const destroy = $effect.root(() => {
		$effect(() => {
			result = create();
		});
	});
	flush();
	return { result, destroy };
}
