<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
{#if v}<box onping={h}><video onplay={h} {...o}></video>{#key k}<leaf {...o}></leaf>{/key}</box>{:else}<other onping={h}></other>{/if}{#each xs as x (x)}<item onping={h} a={x}><leaf {...o}></leaf></item>{/each}{#if v}<Child p={h} q={o}><b onping={k}></b></Child>{/if}
