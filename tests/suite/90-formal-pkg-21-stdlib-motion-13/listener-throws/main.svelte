<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function d(...args) {
		called('d', this, args);
		throw Object.assign(new Error('d'), { code: 'event_test_error' });
	}

	function e(...args) {
		called('e', this, args);
		throw Object.assign(new Error('e'), { code: 'event_test_error' });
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
			removers.push(on(node('a'), 'click', g));
			removers.push(on(document.body, 'click', f));
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers.push(on(node('a'), 'other', e));
			removers.push(on(node('a'), 'other', f));
			removers.push(on(document.body, 'other', g));
		},
		() => {
			dispatch(node('b'), 'other');
		}
	];
</script>

<div data-n="a">
	<div data-n="b" onclick={d}>b</div>
</div>
