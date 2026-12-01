import './media.js';
export * as w from 'svelte/reactivity/window';
export { untrack } from 'svelte';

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

/**
 * Returns a function that reads a derived computed by `fn`.
 * @param {() => any} fn
 */
export function inDerived(fn) {
	const d = $derived.by(fn);
	return () => d;
}

/** @param {any} initial */
export function counter(initial) {
	let value = $state(initial);
	return {
		get: () => value,
		set: (/** @type {any} */ v) => (value = v)
	};
}
