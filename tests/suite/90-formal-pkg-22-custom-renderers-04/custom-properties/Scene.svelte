<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let xs = $derived(state.xs);
</script>
<Child --a={v} --B-c="x{w}" p={v}><b>{w}</b></Child><box><Child --z={w}/></box>{#if v}<Child --only="1" />{/if}<Child p="none" />{#each xs as x (x)}<Child --x={x} p={x} />{/each}
