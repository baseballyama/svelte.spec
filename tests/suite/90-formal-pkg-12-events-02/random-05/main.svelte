<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: { onclick: fn('a') },
		c: { onclickcapture: fn('c-capture', 'prevent') }
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" onclickcapture={function (...args) { called('b-capture', this, args); }}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>
				<div data-n="e">e</div>
			</div>
			<div data-n="f" onclick={function (...args) { called('f', this, args); }}>f</div>
		</div>
	</div>
</div>
