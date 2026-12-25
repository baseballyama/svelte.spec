<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let xs = $derived(state.xs);
</script>
<g><box></box>{#if v}<h2></h2>{:else}<h3></h3>{/if}<sib></sib></g><box></box>{#each xs as x (x)}<li2><box></box></li2>{/each}{#snippet s1(x)}<sn a={x}></sn>{/snippet}<g>{@render s1(v)}</g><sib></sib>
<style>g > box { x: y } h2 + sib { x: y } li2 { x: y } sn { x: y } unused { x: y }</style>
