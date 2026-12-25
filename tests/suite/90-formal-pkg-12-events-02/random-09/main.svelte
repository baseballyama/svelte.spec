<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" ontouchstart={function (...args) { called('a', this, args); }}>
	<div data-n="b" ontouchstart={function (...args) { called('b', this, args); }}>
		<div data-n="c" ontouchstart={function (...args) { called('c', this, args); }}>
			<div data-n="d">
				<div data-n="e" ontouchstart={function (...args) { called('e', this, args); }}>e</div>
			</div>
			<div data-n="f" ontouchstart={function (...args) { called('f', this, args, 'stop'); }}>f</div>
		</div>
	</div>
</div>
