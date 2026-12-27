<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function d(...args) {
		called('d', this, args);
		s0;
	}

	function f(...args) {
		called('f', this, args);
		s1;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', f));
			removers.push(on(document, 'click', f));
		},
		() => effect(() => {
			runs.push(0);
			dispatch(node('b'), 'click');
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

<div data-n="a" onclick={d}>
	<div data-n="b" onclick={d}>b</div>
</div>
