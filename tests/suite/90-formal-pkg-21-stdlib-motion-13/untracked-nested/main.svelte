<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, named, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const t = named('t', new window.EventTarget());
	const u = named('u', new window.EventTarget());

	function h(...args) {
		called('h', this, args);
		dispatch(u, 'y');
		s0;
	}

	function n(...args) {
		called('n', this, args);
		s1;
	}

	function f(...args) {
		called('f', this, args);
		s1;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(t, 'x', h));
			listen(u, 'y', n);
			removers.push(on(u, 'y', f));
		},
		() => effect(() => {
			runs.push(0);
			dispatch(t, 'x');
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
		}
	];
</script>
