export * from 'svelte/store';

/** @param {any} initial */
export function counter(initial) {
	let value = $state(initial);
	return {
		get: () => value,
		set: (/** @type {any} */ v) => (value = v)
	};
}
