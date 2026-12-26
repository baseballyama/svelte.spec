<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	let { q, children } = $props();
	enter("component C1");
</script>
<row>{@render q?.()}{@render (children ?? q)?.()}</row>
