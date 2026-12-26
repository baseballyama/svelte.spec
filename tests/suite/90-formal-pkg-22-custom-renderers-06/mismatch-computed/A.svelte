<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { s, t } = $props();
	enter("component A");
</script>
<box>{@render (s ?? t)?.()}</box>
