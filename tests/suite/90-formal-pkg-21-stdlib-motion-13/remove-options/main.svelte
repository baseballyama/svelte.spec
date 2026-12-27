<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', f, { capture: true }));
			removers.push(on(node('a'), 'click', g));
			removers.push(on(node('a'), 'click', f, { once: true }));
			removers.push(on(node('a'), 'click', f, { passive: true, capture: true }));
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers[0]();
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers[3]();
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers.push(on(node('a'), 'click', f, { once: true, capture: true }));
			removers[4]();
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a">
	<div data-n="b">b</div>
</div>
