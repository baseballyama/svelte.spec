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
{#if v}{@const n1 = v}{#each xs as n2}<button data-X="{n1}" {...o} hidden="k{w}"> <leaf /><!--note 6--></button><button>{w}{v}</button>{:else}{#if n1}{v}<!--note 12--><leaf />{:else}t<leaf />t{/if}{#each xs as n17 (n17)}<!--note 18--> <leaf />{:else}{v} {/each}<svelte:element this={t} style="">t</svelte:element>{/each}{/if}{#await v then n24}{#if n24}{@const n25 = v}<g>{#snippet sn26(xn26)}<leaf />{/snippet}{@render sn26(w)}{@render sn26(n25)}</g>{/if}<g>{#snippet sn28(xn28)}t {/snippet}{@render sn28(w)}{@render sn28(w)}</g>{/await}<g>{#snippet sn31(xn31)}<svelte:boundary>{v}</svelte:boundary><a-b Aa="k{v}" hidden="{xn31}">{#if xn31}{@const n35 = v}{xn31}{/if}</a-b>{/snippet}{@render sn31(w)}{@render sn31(v)}</g>
