<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, named, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	const t = named('t', new window.EventTarget());

	function f(...args) {
		called('f', this, args);
		s0;
	}

	function g(...args) {
		called('g', this, args);
		s1;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			listen(t, 'x', f);
			removers.push(on(t, 'x', g));
		},
		() => effect(() => {
			runs.push(0);
			dispatch(t, 'x');
		}),
		() => {
			s1++;
		},
		() => {
			s0++;
		}
	];
</script>
