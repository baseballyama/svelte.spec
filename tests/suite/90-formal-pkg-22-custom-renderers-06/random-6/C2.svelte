<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	let { children, p } = $props();
	enter("component C2");
</script>
<C4 p={(children ?? p)} q={children} />
