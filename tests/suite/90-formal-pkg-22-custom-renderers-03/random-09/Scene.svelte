<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let t = $derived(state.t);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
 <!--note 2--><leaf />{#each xs as n3 (n3)}<li data-X={w} c:d>{#each xs as n5 (n5)} <leaf />{:else}<leaf /><leaf />{v}{/each}</li>{:else}<g>{#snippet sn11(xn11)}{#key v}t {/key}{/snippet}{@render sn11(w)}{@render sn11(w)}</g>{#if v}{#if v}t{:else} t<leaf />{/if}<box bB="{w}"> <leaf /></box>{:else}t{/if}{/each}
