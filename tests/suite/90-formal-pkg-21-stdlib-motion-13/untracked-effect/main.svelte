<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, named, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const t = named('t', new window.EventTarget());

	function f(...args) {
		called('f', this, args);
		s0;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(t, 'x', f));
			removers.push(on(node('a'), 'x', f, { capture: true }));
		},
		() => effect(() => {
			runs.push(0);
			s1;
			dispatch(t, 'x');
			dispatch(node('a'), 'x');
			s2;
		}),
		() => {
			s0++;
		},
		() => {
			s1++;
		},
		() => {
			s2++;
		},
		() => {
			dispatch(t, 'x');
		}
	];
</script>

<div data-n="a">a</div>
