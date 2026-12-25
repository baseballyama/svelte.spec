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
{w}<viewBox Aa="k{w}" bB={v} title={v}>{w}{#if w}{#key w}{w}  {/key}{:else}<g>{#snippet sn9(xn9)}<leaf /><!--note 11-->t{/snippet}{@render sn9(w)}{@render sn9(w)}</g>{/if}{#key w}{#if v}{@const n14 = v}t{/if}<svelte:boundary>{w}</svelte:boundary>{/key}</viewBox><viewBox bB="{v}" data-X={v} hidden="t" style="e:f">{w}{w}<a-b c:d style="e:f"><svelte:boundary><!--note 23--><leaf /></svelte:boundary></a-b></viewBox>
