<script>
	import { called, dispatch, fn } from './calls.js';
	import { on } from 'svelte/events';

	export const listen = (node, type, handler, options) => on(node, type, handler, options);

	export const page = { dispatch, fn };
</script>

<div data-n="a" onclick={function (...args) { called('a', this, args); }}>
	<div data-n="b" onclick={function (...args) { called('b', this, args, 'prevent'); }} onclickcapture={function (...args) { called('b-capture', this, args); }}>b</div>
	<div data-n="c" onclickcapture={function (...args) { called('c-capture', this, args); }}>c</div>
	<div data-n="d">
		<div data-n="e" onclick={function (...args) { called('e', this, args); }}>
			<div data-n="f">f</div>
		</div>
	</div>
</div>
