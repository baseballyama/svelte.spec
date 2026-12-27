<script>
	let { p, q } = $props();
</script>

<svelte:boundary>
	<p>{await p}</p>

	{#snippet failed()}
		<b>failed</b>
	{/snippet}
</svelte:boundary>
<i>{await q}</i>
