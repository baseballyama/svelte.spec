<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, named, node, removers, run } from './page.svelte.js';

	const t = named('t', new window.EventTarget());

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
			removers.push(on(node('a'), 'click', g));
			removers.push(on(t, 'click', f));
		},
		() => {
			removers[0]();
			removers[0]();
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers.push(on(node('a'), 'click', f));
		},
		() => {
			removers[0]();
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers[2]();
			removers[2]();
		},
		() => {
			dispatch(t, 'click');
		}
	];
</script>

<div data-n="a">a</div>
