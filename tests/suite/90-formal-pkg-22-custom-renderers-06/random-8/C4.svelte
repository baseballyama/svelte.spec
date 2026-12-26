<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { p, children } = $props();
	enter("component C4");
</script>
{@render p?.()}{@render children?.()}
