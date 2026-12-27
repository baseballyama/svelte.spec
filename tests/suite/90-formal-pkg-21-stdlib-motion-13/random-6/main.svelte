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
		args[0].preventDefault();
	}

	function g(...args) {
		called('g', this, args);
		s2;
	}

	function h(...args) {
		called('h', this, args);
		s1;
	}

	function i(...args) {
		called('i', this, args);
		removers[2]?.();
		args[0].stopImmediatePropagation();
	}

	function j(...args) {
		called('j', this, args);
		dispatch(node('b'), 'inner', { bubbles: true });
		s0;
		args[0].preventDefault();
		args[0].stopPropagation();
	}

	function k(...args) {
		called('k', this, args);
		dispatch(node('b'), 'inner', { bubbles: true });
		s2;
		args[0].preventDefault();
	}

	function da(...args) {
		called('da', this, args);
		s1;
		removers[2]?.();
		args[0].stopPropagation();
	}

	function db(...args) {
		called('db', this, args);
	}

	function dc(...args) {
		called('dc', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('c'), 'click', j, { capture: true }));
			removers.push(on(node('a'), 'inner', g));
			listen(node('b'), 'click', f);
			removers.push(on(window, 'click', g, { once: true }));
			removers.push(on(document.body, 'click', i));
			listen(window, 'click', f, { capture: true, once: true, passive: true });
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => effect(() => {
			runs.push(0);
			s0;
			dispatch(document, 'click');
			s0;
		}),
		() => {
			s1++;
		},
		() => {
			removers[0]?.();
			removers.push(on(node('c'), 'click', j, { capture: true }));
			removers.push(on(node('a'), 'inner', h, { capture: true }));
			removers.push(on(node('c'), 'click', k, { capture: true, passive: true }));
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			s0++;
		},
		() => {
			controllers[1].abort();
			removers[3]?.();
		},
		() => {
			dispatch(node('b'), 'click');
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
