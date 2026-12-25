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
<template Aa="{w}" title="{w}"><a-b Aa bB="k{v}" data-X="t" title="k{v}" c:d="{v}"><Child p={w}>{w}</Child></a-b>{w}</template><Child p={w}>{#if w}<svelte:boundary><!--note 9--> t</svelte:boundary>{#each xs as n12 (n12)}{w}{:else}<leaf />{/each}{:else}{v}{#if v}{@const n16 = v}t<!--note 18-->{/if}{/if}<x:Yz Aa><g>{#snippet sn20(xn20)}tt{/snippet}{@render sn20(w)}{@render sn20(w)}</g></x:Yz></Child>{#await v then n23}<svelte:boundary>{#key v}<leaf />{/key}</svelte:boundary><Child p={n23}><x:Yz bB="k{n23}" hidden="k{n23}" {...o}>{v} </x:Yz></Child>{/await}
