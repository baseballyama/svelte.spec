import './match-media.js';
export * from 'svelte/motion';
export * as easing from 'svelte/easing';
export { MediaQuery } from 'svelte/reactivity';
import { Spring, Tween } from 'svelte/motion';

/** Calls fn while a derived is evaluated (the derived is read once, outside any reaction). */
export function inDerived(fn) {
	const d = $derived.by(fn);
	return d;
}

/** Runs fn in an effect root; returns the destroy function. */
export function root(fn) {
	return $effect.root(fn);
}

/** Creates Spring.of / Tween.of in an effect root, reading a $state source. */
export function makeOf(Class, initial, options) {
	const src = $state({ v: initial });
	const calls = [];
	let instance;
	const destroy = $effect.root(() => {
		instance = Class.of(() => {
			calls.push(src.v);
			return src.v;
		}, options);
	});
	return {
		get instance() {
			return instance;
		},
		calls,
		setSource(v) {
			src.v = v;
		},
		destroy
	};
}

/** Logs the given getter in a user effect inside an effect root; returns the destroy function. */
export function watch(get, log) {
	return $effect.root(() => {
		$effect(() => {
			log(get());
		});
	});
}
