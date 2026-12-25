<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };
</script>

<svelte:window ontouchstart={function (...args) { called('window', this, args, 'prevent'); }} />
<svelte:document ontouchstartcapture={function (...args) { called('document', this, args, 'prevent'); }} />
<svelte:body ontouchstart={function (...args) { called('body', this, args, 'prevent'); }} />
<div data-n="a">a</div>
