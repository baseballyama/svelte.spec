<svelte:options runes />
<script>
	import { callback } from '../lib.js';
	let { n, fns, children } = $props();
</script>

<div {@attach fns.b14}>{n}{@render children()}</div><div use:fns.a15></div>
