<script>
	function t(node) {
		console.log(`intro ${node.className}`);
		return {};
	}

	const p = new Promise((r) => setTimeout(() => r('boundary'), 5));
</script>

<svelte:boundary>
	<div class="boundary">{await p}</div>
	<p class="boundary-local" in:t></p>
	{#if true}<p class="boundary-global" in:t|global></p>{/if}
	{#snippet pending()}<i>loading</i>{/snippet}
</svelte:boundary>
