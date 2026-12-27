<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, named, node, removers, run } from './page.svelte.js';

	const t = named('t', new window.EventTarget());

	function f(...args) {
		called('f', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'custom', f));
			removers.push(on(document, 'custom', f));
			removers.push(on(window, 'custom', f));
			removers.push(on(t, 'custom', f));
		},
		() => {
			dispatch(node('b'), 'custom');
		},
		() => {
			dispatch(node('b'), 'custom', { bubbles: false });
		},
		() => {
			dispatch(node('a'), 'custom', { bubbles: false });
		},
		() => {
			dispatch(window, 'custom');
		},
		() => {
			dispatch(t, 'custom', { bubbles: false });
		},
		() => {
			dispatch(node('b'), 'other');
		}
	];
</script>

<div data-n="a">
	<div data-n="b">b</div>
</div>
