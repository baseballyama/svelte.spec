<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		c: { onclick: fn('c') }
	});
</script>

<div data-n="a">
	<div data-n="b" onclick={function (...args) { called('b', this, args); }}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>
				<div data-n="e" onclick={function (...args) { called('e', this, args); }}>
					<div data-n="f">f</div>
				</div>
			</div>
		</div>
	</div>
</div>
