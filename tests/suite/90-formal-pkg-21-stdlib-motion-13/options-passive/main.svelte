<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function p(...args) {
		called('p', this, args);
		args[0].preventDefault();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'x', p, { passive: true }));
			removers.push(on(node('a'), 'y', p, { passive: false }));
			removers.push(on(node('a'), 'z', p));
			removers.push(on(node('a'), 'x', p, { passive: true, capture: true }));
		},
		() => {
			dispatch(node('a'), 'x');
		},
		() => {
			dispatch(node('a'), 'y');
		},
		() => {
			dispatch(node('a'), 'z');
		},
		() => {
			dispatch(node('a'), 'z', { cancelable: false });
		}
	];
</script>

<div data-n="a">a</div>
