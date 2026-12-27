<script>
	let { n, o } = $props();
</script>

<svelte:boundary>
	{@const x = n + 1}
	{const y = n + 2}
	<p>{o.p}</p>
	{#snippet failed()}<b>{x} {y}</b>{/snippet}
</svelte:boundary>
