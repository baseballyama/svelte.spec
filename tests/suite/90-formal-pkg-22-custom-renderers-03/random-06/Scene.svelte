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
<li Aa={v} {...o} c:d={w}>{#if v}{@const n2 = w}t{/if}</li>{#each xs as n4 (n4)}{#if v}<g>{#snippet sn6(xn6)}<!--note 7--><leaf />{/snippet}{@render sn6(w)}{@render sn6(w)}</g>{:else}<!--note 8-->t{/if}<box Aa={w} data-X="t"><x:Yz {...o} Aa={w} bB="k{w}" title={w} hidden={w}>{n4}{v}<leaf /></x:Yz><template bB="t" c:d={w}><leaf /><!--note 17--></template><Child p={v}>{n4} </Child></box><svelte:boundary><!--note 22--><leaf /></svelte:boundary>{:else}<x:Yz {...o} data-X="k{w}" title="" c:d="t"><box {...o} bB="t" c:d="k{w}" style="">t</box><svelte:element this={t} title="{v}" c:d="t"><!--note 27--><leaf /></svelte:element>{#if v} <!--note 31-->{v}{:else}<leaf />tt{/if}</x:Yz>{/each}<Child p={w}>{#key v}<svelte:boundary><!--note 39--><!--note 40--></svelte:boundary>{/key}<leaf /></Child>
