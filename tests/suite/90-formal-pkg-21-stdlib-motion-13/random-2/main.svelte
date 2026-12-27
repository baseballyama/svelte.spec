<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const controllers = [new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
		s1;
	}

	function g(...args) {
		called('g', this, args);
		s1;
		removers[0]?.();
		args[0].preventDefault();
	}

	function h(...args) {
		called('h', this, args);
		s0;
		args[0].stopImmediatePropagation();
	}

	function i(...args) {
		called('i', this, args);
		listen(node('c'), 'inner', g, { capture: true, signal: controllers[0].signal });
		controllers[1].abort();
	}

	function j(...args) {
		called('j', this, args);
		removers[1]?.();
		dispatch(node('a'), 'inner', { bubbles: true });
		s1;
		args[0].stopImmediatePropagation();
	}

	function k(...args) {
		called('k', this, args);
		dispatch(node('c'), 'inner', { bubbles: true });
		s0;
		args[0].stopPropagation();
	}

	function da(...args) {
		called('da', this, args);
		controllers[1].abort();
		args[0].stopPropagation();
		args[0].stopImmediatePropagation();
	}

	function db(...args) {
		called('db', this, args);
		s1;
		removers[4]?.();
	}

	function dc(...args) {
		called('dc', this, args);
		s2;
		removers[2]?.();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'inner', h, { passive: true, signal: controllers[0].signal }));
			removers.push(on(node('c'), 'click', j));
			listen(node('a'), 'click', k);
			removers.push(on(node('b'), 'click', k, { capture: true, once: true, signal: controllers[1].signal }));
			listen(node('a'), 'click', h, { capture: true, signal: controllers[0].signal });
			removers.push(on(node('a'), 'click', f, { capture: true, once: true }));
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
			s0++;
		},
		() => {
			removers[0]?.();
			removers.push(on(node('b'), 'click', j, { capture: true, once: true }));
			removers.push(on(node('b'), 'click', k, { once: true }));
			listen(node('a'), 'inner', h, { signal: controllers[1].signal });
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			s1++;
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
