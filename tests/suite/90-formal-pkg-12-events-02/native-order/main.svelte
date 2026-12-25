<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args); }}>
		<div data-n="c" onclick={function (...args) { called('c', this, args); }}>c</div>
	</div>
	<div data-n="p" onclick={function (...args) { called('p', this, args); }}>
		<div data-n="q" onclick={function (...args) { called('q', this, args); }}>q</div>
	</div>
</div>
