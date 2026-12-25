<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args); }}>
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>
			<div data-n="d" onclick={function (...args) { called('d', this, args); }}>
				<div data-n="e">e</div>
			</div>
		</div>
	</div>
</div>
