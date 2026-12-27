<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function f(...args) {
		called('f', this, args);
	}

	function n(...args) {
		called('n', this, args);
		dispatch(node('b'), 'click');
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', n, { once: true }));
			removers.push(on(node('a'), 'click', f, { once: true }));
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
