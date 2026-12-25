<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<svelte:element this={'p'}>{let v = $state.raw(1)}{const n = v}{n}</svelte:element>
<svelte:boundary>{let v = $state.raw(1)}{const n = v}{n}</svelte:boundary>
<svelte:head>{let v = $state.raw(1)}{const n = v}{n}<meta /></svelte:head>
{#key y}{let v = $state.raw(1)}{const n = v}{n}{/key}
{#await y}{let v = $state.raw(1)}{const n = v}{n}{:then z}{let v = $state.raw(1)}{const n = v}{n}{:catch e}{let v = $state.raw(1)}{const n = v}{n}{/await}
{#each [1] as i}{:else}{let v = $state.raw(1)}{const n = v}{n}{/each}
