<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const controllers = [new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
		removers[3]?.();
	}

	function g(...args) {
		called('g', this, args);
	}

	function h(...args) {
		called('h', this, args);
		s0;
		removers[2]?.();
	}

	function i(...args) {
		called('i', this, args);
		args[0].preventDefault();
	}

	function j(...args) {
		called('j', this, args);
		dispatch(node('c'), 'inner', { bubbles: true });
		s0;
		args[0].preventDefault();
	}

	function k(...args) {
		called('k', this, args);
		listen(document.body, 'click', g);
		dispatch(node('a'), 'inner', { bubbles: false });
		s1;
		args[0].preventDefault();
	}

	function da(...args) {
		called('da', this, args);
		s1;
		args[0].preventDefault();
	}

	function db(...args) {
		called('db', this, args);
		s2;
		args[0].preventDefault();
	}

	function dc(...args) {
		called('dc', this, args);
		s0;
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', g));
			removers.push(on(node('a'), 'click', k, { capture: true, signal: controllers[1].signal }));
			removers.push(on(node('a'), 'click', j, { capture: true }));
			listen(node('c'), 'inner', g, { capture: true, signal: controllers[0].signal });
			removers.push(on(node('c'), 'click', j));
			listen(node('b'), 'click', f, { once: true, passive: false });
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => effect(() => {
			runs.push(0);
			s1;
			dispatch(node('c'), 'click');
			s2;
		}),
		() => {
			s0++;
		},
		() => {
			removers[3]?.();
			listen(window, 'inner', i, { capture: true, passive: true });
			removers.push(on(document, 'click', j, { capture: true }));
			removers.push(on(node('c'), 'click', k));
		},
		() => {
			dispatch(document, 'click');
		},
		() => {
			s1++;
		},
		() => {
			controllers[1].abort();
			removers[0]?.();
		},
		() => {
			dispatch(node('a'), 'click');
			dispatch(node('a'), 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
