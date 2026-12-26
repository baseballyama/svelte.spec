<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	let { what } = $props();
	enter(what);
</script>
