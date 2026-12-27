<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function r(...args) {
		called('r', this, args);
		removers[0]();
		removers[2]();
		removers[3]();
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
			removers.push(on(node('b'), 'click', r));
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('b'), 'click', g));
			removers.push(on(node('a'), 'click', g));
			removers.push(on(node('a'), 'click', f));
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
