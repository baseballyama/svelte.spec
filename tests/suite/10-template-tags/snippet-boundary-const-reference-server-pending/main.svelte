<script>
	let { n = 1 } = $props();
</script>

<svelte:boundary>
	{@const x = n + 1}
	<p>{x}</p>
	{#snippet pending()}<i>{x}</i>{/snippet}
</svelte:boundary>
<svelte:boundary>
	{const y = n + 2}
	<p>{y}</p>
	{#snippet pending()}<i>{y}</i>{/snippet}
</svelte:boundary>
