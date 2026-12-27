<script>
	import { on } from 'svelte/events';
	import { called, dispatch, effect, finish, listen, node, removers, run, runs } from './page.svelte.js';

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	const controllers = [new window.AbortController(), new window.AbortController()];

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
		args[0].preventDefault();
	}

	function h(...args) {
		called('h', this, args);
		removers[4]?.();
		args[0].preventDefault();
	}

	function i(...args) {
		called('i', this, args);
		s2;
	}

	function j(...args) {
		called('j', this, args);
		s1;
		removers.push(on(node('c'), 'inner', h));
		dispatch(node('b'), 'inner', { bubbles: true });
		s2;
	}

	function k(...args) {
		called('k', this, args);
		s2;
		dispatch(node('a'), 'inner', { bubbles: true });
		s2;
	}

	function da(...args) {
		called('da', this, args);
		s2;
		args[0].preventDefault();
		args[0].stopPropagation();
	}

	function db(...args) {
		called('db', this, args);
		args[0].preventDefault();
	}

	function dc(...args) {
		called('dc', this, args);
		s2;
		removers[0]?.();
		args[0].preventDefault();
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			listen(document, 'click', h);
			removers.push(on(node('b'), 'click', j, { capture: true, passive: false }));
			listen(document.body, 'click', h, { once: true });
			listen(node('c'), 'click', g);
			listen(node('a'), 'click', k);
			removers.push(on(window, 'click', i));
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => effect(() => {
			runs.push(0);
			s1;
			dispatch(document, 'click');
			s2;
		}),
		() => {
			s0++;
		},
		() => {
			removers[3]?.();
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('a'), 'inner', f, { once: true }));
			removers.push(on(node('c'), 'click', f));
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			s0++;
		},
		() => {
			controllers[1].abort();
			removers[0]?.();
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
