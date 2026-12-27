<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, named, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	const t = named('t', new window.EventTarget());

	function e(...args) {
		called('e', this, args);
		s0;
		throw Object.assign(new Error('e'), { code: 'event_test_error' });
	}

	function f(...args) {
		called('f', this, args);
		s0;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(t, 'x', e));
			removers.push(on(t, 'x', f));
		},
		() => effect(() => {
			runs.push(0);
			dispatch(t, 'x');
			s1;
		}),
		() => {
			s0++;
		},
		() => {
			s1++;
		}
	];
</script>
