<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: { onclick: fn('a', 'stop') },
		c: { onclick: fn('c', 'prevent') },
		f: { onclick: fn('f') }
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b">
		<div data-n="c" {...objects.c}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>d</div>
		</div>
	</div>
	<div data-n="e" onclick={function (...args) { called('e', this, args); }}>
		<div data-n="f" {...objects.f}>f</div>
	</div>
</div>
