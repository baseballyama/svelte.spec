<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, listen, node, removers, run } from './page.svelte.js';

	function fb(...args) {
		called('fb', this, args);
		args[0].stopImmediatePropagation();
	}

	function i(...args) {
		called('i', this, args);
		args[0].stopImmediatePropagation();
	}

	function f(...args) {
		called('f', this, args);
	}

	function g(...args) {
		called('g', this, args);
	}

	export const page = { finish, run };
	export const steps = [
		() => {
			removers.push(on(node('a'), 'click', f));
			listen(node('a'), 'click', g);
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers.push(on(node('a'), 'other', f));
			removers.push(on(node('a'), 'other', i));
			removers.push(on(node('a'), 'other', g));
			removers.push(on(document.body, 'other', g));
		},
		() => {
			dispatch(node('b'), 'other');
		},
		() => {
			listen(node('b'), 'click', i);
			removers.push(on(node('b'), 'click', g));
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a">
	<div data-n="b" onclick={fb}>b</div>
</div>
