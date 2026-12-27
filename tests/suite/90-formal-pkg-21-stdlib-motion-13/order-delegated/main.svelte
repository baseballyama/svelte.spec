<script>
	import { on } from 'svelte/events';
	import { called, dispatch, finish, node, removers, run } from './page.svelte.js';

	function fa(...args) {
		called('fa', this, args);
	}

	function fb(...args) {
		called('fb', this, args);
	}

	function fc(...args) {
		called('fc', this, args);
	}

	function fd(...args) {
		called('fd', this, args);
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
			removers.push(on(node('a'), 'click', g));
			removers.push(on(document, 'click', f));
			removers.push(on(document.body, 'click', g));
		},
		() => {
			dispatch(node('d'), 'click');
		},
		() => {
			dispatch(node('c'), 'click');
		},
		() => {
			dispatch(node('b'), 'click');
		},
		() => {
			removers.push(on(node('c'), 'click', g));
			removers[0]();
		},
		() => {
			dispatch(node('d'), 'click');
		}
	];
</script>

<div data-n="a" onclick={fa}>
	<div data-n="b" onclick={fb}>
		<div data-n="c" onclick={fc}>
			<div data-n="d" onclick={fd}>d</div>
		</div>
	</div>
</div>
