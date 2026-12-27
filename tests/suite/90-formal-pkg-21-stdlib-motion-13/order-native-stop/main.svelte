<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, listen, node, removers, run } from './page.svelte.js';

	function fa(...args) {
		called('fa', this, args);
	}

	function fb(...args) {
		called('fb', this, args);
	}

	function fc(...args) {
		called('fc', this, args);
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
			listen(node('b'), 'click', n);
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('b'), 'click', g));
			removers.push(on(node('a'), 'click', g));
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			dispatch(node('b'), 'click');
		}
	];
</script>

<div data-n="a" onclick={fa}>
	<div data-n="b" onclick={fb}>
		<div data-n="c" onclick={fc}>c</div>
	</div>
</div>
