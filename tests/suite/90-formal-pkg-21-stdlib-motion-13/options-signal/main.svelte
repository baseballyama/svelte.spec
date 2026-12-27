<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, named, node, removers, run } from './page.svelte.js';

	const t = named('t', new window.EventTarget());
	const controllers = [new window.AbortController(), new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	function x(...args) {
		called('x', this, args);
		controllers[1].abort();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', f, { signal: controllers[0].signal }));
			removers.push(on(t, 'click', f, { signal: controllers[0].signal, capture: true }));
			removers.push(on(node('a'), 'click', x));
			removers.push(on(node('a'), 'click', g, { signal: controllers[1].signal }));
		},
		() => {
			dispatch(t, 'click');
		},
		() => {
			controllers[0].abort();
		},
		() => {
			dispatch(t, 'click');
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers.push(on(node('a'), 'click', f, { signal: controllers[0].signal }));
			removers.push(on(node('a'), 'click', g, { signal: controllers[2].signal }));
			removers[4]();
		},
		() => {
			dispatch(node('a'), 'click');
		}
	];
</script>

<div data-n="a">a</div>
