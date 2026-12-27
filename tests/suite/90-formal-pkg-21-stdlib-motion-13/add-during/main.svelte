<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function h(...args) {
		called('h', this, args);
		removers.push(on(node('b'), 'click', f));
		removers.push(on(node('a'), 'click', g));
		removers[0]();
	}

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('b'), 'click', h));
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a">
	<div data-n="b">b</div>
</div>
