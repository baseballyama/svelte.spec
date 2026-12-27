<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, listen, node, removers, run } from './page.svelte.js';

	function fb(...args) {
		called('fb', this, args);
		args[0].stopPropagation();
	}

	function n(...args) {
		called('n', this, args);
		args[0].stopPropagation();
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
			listen(node('a'), 'click', n);
			removers.push(on(node('a'), 'click', g));
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a">
	<div data-n="b" onclick={fb}>b</div>
</div>
