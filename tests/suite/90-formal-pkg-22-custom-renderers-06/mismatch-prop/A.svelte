<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { s } = $props();
	enter("component A");
</script>
<box>{@render s?.()}</box>
