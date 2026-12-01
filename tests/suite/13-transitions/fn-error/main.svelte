<script>
	let showIntro = $state(false);
	let showOutro = $state(true);

	function bad(node, params, { direction }) {
		throw new Error(`boom ${node.className}`);
	}
</script>

<button onclick={() => (showIntro = !showIntro)}>intro</button>
<button onclick={() => (showOutro = !showOutro)}>outro</button>

<svelte:boundary onerror={(e) => console.log(`caught ${e.message}`)}>
	{#if showIntro}<p class="intro" transition:bad></p>{/if}
	{#snippet failed()}<i>intro failed</i>{/snippet}
</svelte:boundary>

<svelte:boundary onerror={(e) => console.log(`caught ${e.message}`)}>
	{#if showOutro}<p class="outro" transition:bad></p>{/if}
	{#snippet failed()}<i>outro failed</i>{/snippet}
</svelte:boundary>
