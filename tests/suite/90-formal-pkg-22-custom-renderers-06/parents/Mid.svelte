<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	let { children } = $props();
	enter("component Mid");
</script>
<Dom /><mid>{@render children?.()}<Dom /></mid>
