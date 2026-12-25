<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args, 'stop'); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args); }}>
		<div data-n="c" onclick={function (...args) { called('c', this, args, 'stop'); }}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>d</div>
		</div>
		<div data-n="e" onclick={function (...args) { called('e', this, args, 'imm'); }}>e</div>
		<div data-n="f" onclick={function (...args) { called('f', this, args); }}>f</div>
	</div>
</div>
