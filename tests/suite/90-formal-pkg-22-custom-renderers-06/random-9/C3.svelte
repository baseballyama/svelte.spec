<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	import EnterA from './EnterA.svelte';
	let { q, p, children } = $props();
	enter("component C3");
</script>
<C4 p={q}><EnterA what="snippet children of C3" /><box><C4 q={p}><EnterA what="snippet children of C3" /><C4 p={children}><EnterA what="snippet children of C3" />t</C4><C4><EnterA what="snippet children of C3" />t</C4><C4 /></C4></box></C4>
