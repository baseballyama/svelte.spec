export * from 'svelte/events';

/** Runs fn in an effect root with a user effect; returns the destroy function. */
export function inEffect(fn) {
	return $effect.root(() => {
		$effect(fn);
	});
}

export function makeState(v) {
	const s = $state({ v });
	return s;
}
