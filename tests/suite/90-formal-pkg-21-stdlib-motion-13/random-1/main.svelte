<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const controllers = [new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
		s0;
	}

	function g(...args) {
		called('g', this, args);
		removers[4]?.();
	}

	function h(...args) {
		called('h', this, args);
	}

	function i(...args) {
		called('i', this, args);
	}

	function j(...args) {
		called('j', this, args);
		s0;
		dispatch(window, 'inner', { bubbles: true });
		s2;
	}

	function k(...args) {
		called('k', this, args);
		dispatch(node('c'), 'inner', { bubbles: true });
		s2;
	}

	function da(...args) {
		called('da', this, args);
	}

	function db(...args) {
		called('db', this, args);
		s0;
	}

	function dc(...args) {
		called('dc', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', h, { signal: controllers[1].signal }));
			removers.push(on(window, 'click', f));
			listen(node('c'), 'inner', i);
			removers.push(on(node('b'), 'click', k, { capture: true, once: true, signal: controllers[1].signal }));
			listen(node('a'), 'click', i);
			listen(document, 'click', h, { capture: true });
		},
		() => {
			dispatch(document, 'click');
		},
		() => effect(() => {
			runs.push(0);
			s1;
			dispatch(node('c'), 'click');
			s0;
		}),
		() => {
			s0++;
		},
		() => {
			removers[3]?.();
			removers.push(on(node('c'), 'click', f, { once: true }));
			listen(document, 'click', j, { once: true });
			removers.push(on(document, 'click', i));
		},
		() => {
			dispatch(document, 'click');
		},
		() => {
			s0++;
		},
		() => {
			controllers[1].abort();
			removers[1]?.();
		},
		() => {
			dispatch(node('b'), 'click');
			dispatch(document, 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
