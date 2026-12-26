<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	let { p } = $props();
	enter("component C0");
</script>
{#if true}<C1 />{/if}<C1 q={p} />
