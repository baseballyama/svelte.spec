<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<p>{let v = $state.raw(1)}{const n = v}{n}</p>
<C>{let v = $state.raw(1)}{const n = v}{n}</C>
{#if y}{let v = $state.raw(1)}{const n = v}{n}{:else}{let v = $state.raw(1)}{const n = v}{n}{/if}
{#each [1] as i}{let v = $state.raw(1)}{const n = v}{n}{/each}
{#snippet q()}{let v = $state.raw(1)}{const n = v}{n}{/snippet}
