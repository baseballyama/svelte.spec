<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let w = $derived(state.w);
	let t = $derived(state.t);
	let xs = $derived(state.xs);
</script>
<svelte:element this={t}><svelte:element this={'Fixed'} a={t}><u></u></svelte:element></svelte:element>{#each xs as x (x)}<svelte:element this={x} a={x}>{x}</svelte:element>{/each}<Child tag={w}><s></s></Child>
