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
 {#each xs as n2 (n2)}{#await v then n3}<button Aa="k{w}" data-X="t">{v}<!--note 6--></button>{/await}<button c:d="{v}">{w}{#await v then n9} <!--note 11-->{n2}{/await}</button><box bB={v}><svelte:boundary>{n2}{v}</svelte:boundary></box>{:else}{#key v}{#if w}<leaf /><leaf />t{:else}  {/if}<svelte:element this="Lit" Aa="" bB="{w}" c:d="k{w}" {...o}><leaf /> </svelte:element>{#if v}{@const n27 = w}<leaf /><!--note 29-->{/if}{/key}<svelte:element this={t} bB="{w}"><viewBox Aa={v} hidden={v} c:d="" {...o}> <!--note 33--><leaf /></viewBox> <button {...o} style="e:f"> </button></svelte:element><svelte:element this={t} Aa={w} bB data-X="k{v}" title hidden="" c:d="{v}"><svelte:boundary><leaf />t</svelte:boundary>{w}{#if w}{@const n42 = v} t<leaf />{/if}</svelte:element>{/each}
