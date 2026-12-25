<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args); }}>
	<div data-n="b">
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>
			<div data-n="d" onclick={function (...args) { called('d', this, args, 'stop'); }}>d</div>
			<div data-n="e" onclick={function (...args) { called('e', this, args); }}>e</div>
		</div>
	</div>
</div>
