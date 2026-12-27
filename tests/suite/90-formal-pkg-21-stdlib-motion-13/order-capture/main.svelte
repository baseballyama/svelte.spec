<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, listen, node, removers, run } from './page.svelte.js';

	function fa(...args) {
		called('fa', this, args);
	}

	function fb(...args) {
		called('fb', this, args);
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
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('a'), 'click', f, { capture: true }));
			removers.push(on(window, 'click', g, { capture: true }));
			listen(node('a'), 'click', g, { capture: true });
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a" onclick={fa}>
	<div data-n="b" onclick={fb}>b</div>
</div>
