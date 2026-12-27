<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, named, node, removers, run } from './page.svelte.js';

	const t = named('t', new window.EventTarget());
	const controllers = [new window.AbortController()];

	function h(...args) {
		called('h', this, args);
		removers.push(on(node('a'), 'click', g));
		removers[1]();
		controllers[0].abort();
		dispatch(t, 'click');
		dispatch(node('a'), 'click', { bubbles: false });
	}

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	function k(...args) {
		called('k', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('b'), 'click', h));
			removers.push(on(node('b'), 'click', g));
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('a'), 'click', k, { signal: controllers[0].signal }));
			removers.push(on(node('a'), 'click', f));
			removers.push(on(t, 'click', k));
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a">
	<div data-n="b">b</div>
</div>
