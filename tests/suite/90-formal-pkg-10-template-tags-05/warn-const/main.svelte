<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
<C>{@const n0 = v}</C>
<svelte:component this={C}>{@const n1 = v}</svelte:component>
<svelte:boundary>{@const n2 = v}</svelte:boundary>
{#if y}{:else}{@const n3 = v}{/if}
{#key y}{@const n4 = v}{/key}
{#each [1] as i}{:else}{@const n5 = v}{/each}
{#await y}{@const n6 = v}{:then z}{@const m6 = v}{/await}
{#if y}{const a = 1}{#if y}{const b = 2}{@const n7 = v}{/if}{/if}
