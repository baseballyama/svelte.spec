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
	}

	function g(...args) {
		called('g', this, args);
		s0;
		removers[0]?.();
		controllers[1].abort();
		args[0].preventDefault();
		args[0].stopPropagation();
		args[0].stopImmediatePropagation();
	}

	function h(...args) {
		called('h', this, args);
	}

	function i(...args) {
		called('i', this, args);
		s2;
		args[0].preventDefault();
		args[0].stopPropagation();
	}

	function j(...args) {
		called('j', this, args);
		s1;
		removers.push(on(document.body, 'click', i, { passive: false }));
		dispatch(node('a'), 'inner', { bubbles: true });
		s2;
	}

	function k(...args) {
		called('k', this, args);
		controllers[1].abort();
		dispatch(node('a'), 'inner', { bubbles: true });
		s1;
		args[0].preventDefault();
	}

	function da(...args) {
		called('da', this, args);
		args[0].stopPropagation();
	}

	function db(...args) {
		called('db', this, args);
	}

	function dc(...args) {
		called('dc', this, args);
		args[0].stopPropagation();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(window, 'click', h));
			removers.push(on(window, 'click', j));
			removers.push(on(node('c'), 'click', f));
			listen(node('a'), 'click', j);
			removers.push(on(node('a'), 'click', f));
			removers.push(on(node('b'), 'click', i));
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => effect(() => {
			runs.push(0);
			s1;
			dispatch(node('c'), 'click');
			s1;
		}),
		() => {
			s1++;
		},
		() => {
			removers[3]?.();
			removers.push(on(node('b'), 'click', k));
			listen(node('a'), 'click', h, { capture: true, signal: controllers[1].signal });
			removers.push(on(node('c'), 'click', f, { capture: true, signal: controllers[0].signal }));
		},
		() => {
			dispatch(node('c'), 'click');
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
			dispatch(node('c'), 'click');
		}
	];
</script>

<div data-n="a" onclick={da}>
	<div data-n="b" onclick={db}>
		<div data-n="c" onclick={dc}>c</div>
	</div>
</div>
