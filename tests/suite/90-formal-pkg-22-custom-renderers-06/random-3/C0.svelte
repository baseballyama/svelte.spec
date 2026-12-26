<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	let { p, q } = $props();
	enter("component C0");
</script>
<C1 p={p} /><C4 p={q} />
