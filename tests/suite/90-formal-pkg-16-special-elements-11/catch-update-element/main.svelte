<script>
	import { flushSync, mount } from 'svelte';
	import App from './App.svelte';
	import { source, take, threw, timers } from './lib.svelte.js';

	let target;

	/** Calls a function; an exception is logged. */
	function attempt(where, fn) {
		try {
			fn();
		} catch (error) {
			threw(where, error);
		}
	}
	/** Performs an operation in a flush, and returns what happened. */
	function perform(where, fn) {
		attempt('flush threw', () => flushSync(() => attempt(where, fn)));
		return take(target);
	}

	export const start = () => perform('mount threw', () => void mount(App, { target }));
	export const set = (values) => perform('set threw', () => void Object.assign(source, values));
	export const timer = (k) => perform('uncaught', timers[k]);
	/** An exception of an event handler is reported to the window. */
	export function click(k) {
		const uncaught = (event) => threw('uncaught', event.error);
		window.addEventListener('error', uncaught);
		try {
			return perform('click threw', () => target.querySelectorAll('[data-code]')[k].click());
		} finally {
			window.removeEventListener('error', uncaught);
		}
	}
</script>

<div bind:this={target}></div>
