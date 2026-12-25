<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		b: { onclick: fn('b') }
	});
</script>

<div data-n="a">
	<div data-n="b" {...objects.b}>
		<div data-n="c">c</div>
		<div data-n="d" onclickcapture={function (...args) { called('d-capture', this, args); }}>d</div>
	</div>
</div>
<div data-n="e" onclickcapture={function (...args) { called('e-capture', this, args); }}>e</div>
<div data-n="f">f</div>
