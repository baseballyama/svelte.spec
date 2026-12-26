<svelte:options customRenderer="./n.js" />
<script>
	import { enter } from './record.js';
	let { children, s } = $props();
	enter("component Mid");
</script>
<mid>{@render children?.()}</mid>{@render s?.()}
