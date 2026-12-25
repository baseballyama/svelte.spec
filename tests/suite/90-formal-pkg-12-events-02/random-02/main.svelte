<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };

	let objects = $state.raw({
		a: { onclick: fn('a') },
		b: { onclick: fn('b') }
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" {...objects.b}>
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>
			<div data-n="d" onclickcapture={function (...args) { called('d-capture', this, args); }}>d</div>
		</div>
	</div>
	<div data-n="e" onclick={function (...args) { called('e', this, args); }}>
		<div data-n="f" onclick={function (...args) { called('f', this, args, 'stop'); }}>f</div>
	</div>
</div>
