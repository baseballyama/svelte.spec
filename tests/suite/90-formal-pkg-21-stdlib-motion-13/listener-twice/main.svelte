<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, listen, node, removers, run } from './page.svelte.js';

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', f));
			listen(node('a'), 'click', g);
			removers.push(on(node('a'), 'click', f));
			listen(node('a'), 'click', g);
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers[0]();
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers[1]();
		},
		() => {
			dispatch(node('a'), 'click');
		}
	];
</script>

<div data-n="a">a</div>
