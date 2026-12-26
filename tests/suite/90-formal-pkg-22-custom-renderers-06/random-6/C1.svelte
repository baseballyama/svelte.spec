<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	let { p, children } = $props();
	enter("component C1");
</script>
<cell>{@render (p ?? p)?.()}<C2 p={children} />{#key 0}<cell><C3 q={children} /></cell>{/key}</cell>{@render (children ?? p)?.()}
