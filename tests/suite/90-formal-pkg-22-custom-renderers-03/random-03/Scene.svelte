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
<a-b Aa="t" title="k{w}">{#if v}{#if v}t{w} {:else}<leaf /><leaf />{/if}{#await v then n9}t{/await}{:else}<!--note 11--><viewBox {...o} bB="{v}" data-X={w}><leaf /></viewBox>{/if}<svelte:element this={t} bB="k{w}" hidden=""><template title="{w}" hidden="k{v}" c:d={w}> </template><g>{#snippet sn17(xn17)}<leaf />{v} {/snippet}{@render sn17(w)}{@render sn17(v)}</g></svelte:element></a-b><svelte:boundary><viewBox bB={w} data-X hidden={w}><svelte:element this="Lit" Aa={w} {...o} c:d="{w}">{v}<!--note 25--></svelte:element>{#key v}<leaf />{/key}<Child p={v}>t{v} </Child></viewBox><li Aa bB data-X="k{v}" title={v}><!--note 33-->{#if w}{@const n34 = v}{w}<leaf />{/if}<box bB={v} {...o} hidden="{v}" c:d>{v} {v}</box></li></svelte:boundary>
