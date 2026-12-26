<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	enter("component C3");
</script>
<C4 />
