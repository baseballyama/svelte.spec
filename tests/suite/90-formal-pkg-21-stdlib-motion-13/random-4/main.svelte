<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const controllers = [new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
		s2;
		listen(node('a'), 'click', k);
	}

	function g(...args) {
		called('g', this, args);
		s1;
		args[0].preventDefault();
	}

	function h(...args) {
		called('h', this, args);
		s1;
		removers[2]?.();
		args[0].preventDefault();
	}

	function i(...args) {
		called('i', this, args);
		s0;
		removers[1]?.();
		args[0].stopPropagation();
	}

	function j(...args) {
		called('j', this, args);
		s1;
		dispatch(node('c'), 'inner', { bubbles: false });
		s1;
	}

	function k(...args) {
		called('k', this, args);
		s1;
		controllers[0].abort();
		dispatch(node('a'), 'inner', { bubbles: false });
		s0;
	}

	function da(...args) {
		called('da', this, args);
		removers[2]?.();
		removers.push(on(document.body, 'click', g, { capture: true, once: true }));
	}

	function db(...args) {
		called('db', this, args);
		args[0].stopImmediatePropagation();
	}

	function dc(...args) {
		called('dc', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(document.body, 'click', g));
			listen(document.body, 'click', k);
			listen(window, 'click', f);
			removers.push(on(node('c'), 'click', g));
			removers.push(on(node('c'), 'inner', i, { signal: controllers[1].signal }));
			listen(node('c'), 'inner', g, { signal: controllers[0].signal });
		},
		() => {
			dispatch(document, 'click');
		},
		() => effect(() => {
			runs.push(0);
			s2;
			dispatch(node('c'), 'click');
			s0;
		}),
		() => {
			s0++;
		},
		() => {
			removers[3]?.();
			listen(node('a'), 'click', j, { capture: true });
			removers.push(on(node('b'), 'click', h, { passive: false }));
			removers.push(on(node('b'), 'inner', h, { capture: true, signal: controllers[1].signal }));
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			s0++;
		},
		() => {
			controllers[1].abort();
			removers[3]?.();
		},
		() => {
			dispatch(node('c'), 'click');
			dispatch(node('c'), 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
