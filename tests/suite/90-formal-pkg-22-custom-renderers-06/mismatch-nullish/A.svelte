<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { s, missing, t } = $props();
	enter("component A");
</script>
<box>{@render s?.()}</box>{@render missing?.()}{@render (s ?? missing)?.()}{@render (s ?? t)?.()}
