<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };
</script>

<svelte:window ontouchmove={function (...args) { called('window', this, args, 'prevent'); }} />
<svelte:document ontouchmovecapture={function (...args) { called('document', this, args, 'prevent'); }} />
<svelte:body ontouchmove={function (...args) { called('body', this, args, 'prevent'); }} />
<div data-n="a">a</div>
