<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	let { q } = $props();
	enter("component C3");
</script>
<C4 q={q} />
