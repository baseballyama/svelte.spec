<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		d: { ontouchstart: fn('d', 'prevent') }
	});
</script>

<div data-n="a" ontouchstart={function (...args) { called('a', this, args, 'prevent'); }}>
	<div data-n="b">
		<div data-n="c" ontouchstart={function (...args) { called('c', this, args, 'prevent'); }}>c</div>
		<div data-n="d" {...objects.d}>d</div>
	</div>
</div>
<div data-n="p">
	<div data-n="q" ontouchstart={function (...args) { called('q', this, args, 'prevent'); }}>q</div>
</div>
