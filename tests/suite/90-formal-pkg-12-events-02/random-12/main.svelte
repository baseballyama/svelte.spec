<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: { ontouchstart: fn('a') },
		c: { ontouchstart: fn('c') },
		d: { ontouchstartcapture: fn('d-capture', 'prevent') },
		f: {  }
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" ontouchstart={function (...args) { called('b', this, args); }}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" {...objects.d}>d</div>
			<div data-n="e" ontouchstart={function (...args) { called('e', this, args, 'stop'); }}>e</div>
		</div>
	</div>
	<div data-n="f" {...objects.f}>f</div>
</div>
