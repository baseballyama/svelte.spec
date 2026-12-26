<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	let { children } = $props();
	enter("component C2");
</script>
<C3 q={children} />
