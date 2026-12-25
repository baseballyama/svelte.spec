<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#if o}{@const a = 1}{a}{:else if y}{@const a = 1}{a}{:else}{@const a = 1}{a}{/if}
{#each [1] as i}{@const a = 1}{a}{:else}{@const a = 1}{a}{/each}
{#await o}{@const a = 1}{a}{:then v}{@const a = 1}{a}{:catch e}{@const a = 1}{a}{/await}
{#key o}{@const a = 1}{a}{/key}
<C>{@const a = 1}{a}</C>
<C><svelte:fragment slot="x">{@const a = 1}{a}</svelte:fragment></C>
<C><p slot="x">{@const a = 1}{a}</p></C>
<C><svelte:element this={'p'} slot="x">{@const a = 1}{a}</svelte:element></C>
<svelte:component this={C}>{@const a = 1}{a}</svelte:component>
<svelte:boundary>{@const a = 1}{a}</svelte:boundary>
{#snippet q()}{@const a = 1}{a}{/snippet}
