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
		removers[4]?.();
	}

	function h(...args) {
		called('h', this, args);
		removers[1]?.();
		args[0].stopPropagation();
	}

	function i(...args) {
		called('i', this, args);
		args[0].preventDefault();
		args[0].stopPropagation();
	}

	function j(...args) {
		called('j', this, args);
		s0;
		dispatch(document, 'inner', { bubbles: true });
		s1;
		args[0].preventDefault();
	}

	function k(...args) {
		called('k', this, args);
		s1;
		dispatch(window, 'inner', { bubbles: true });
		s1;
	}

	function da(...args) {
		called('da', this, args);
		args[0].preventDefault();
	}

	function db(...args) {
		called('db', this, args);
	}

	function dc(...args) {
		called('dc', this, args);
		args[0].stopPropagation();
		args[0].stopImmediatePropagation();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('c'), 'click', g, { once: true }));
			removers.push(on(node('a'), 'click', h, { capture: true }));
			removers.push(on(window, 'click', j, { signal: controllers[0].signal }));
			listen(node('b'), 'click', k);
			listen(document, 'inner', g, { passive: true });
			removers.push(on(node('c'), 'click', i, { signal: controllers[1].signal }));
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => effect(() => {
			runs.push(0);
			s0;
			dispatch(document, 'click');
			s2;
		}),
		() => {
			s1++;
		},
		() => {
			removers[3]?.();
			removers.push(on(node('b'), 'click', j, { capture: true }));
			listen(node('a'), 'click', g);
			removers.push(on(node('a'), 'inner', h, { capture: true, passive: false, signal: controllers[0].signal }));
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			s2++;
		},
		() => {
			controllers[1].abort();
			removers[2]?.();
		},
		() => {
			dispatch(node('c'), 'click');
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
