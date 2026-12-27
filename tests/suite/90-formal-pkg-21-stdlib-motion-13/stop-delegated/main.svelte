<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function fa(...args) {
		called('fa', this, args);
	}

	function fb(...args) {
		called('fb', this, args);
		args[0].stopPropagation();
	}

	function fc(...args) {
		called('fc', this, args);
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
			removers.push(on(node('b'), 'click', f));
			removers.push(on(node('c'), 'click', g));
			removers.push(on(document, 'click', f));
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			dispatch(node('a'), 'click');
		},
		() => {
			removers[2]();
			removers[3]();
		},
		() => {
			dispatch(node('c'), 'click');
		}
	];
</script>

<div data-n="a" onclick={fa}>
	<div data-n="b" onclick={fb}>
		<div data-n="c" onclick={fc}>c</div>
	</div>
</div>
