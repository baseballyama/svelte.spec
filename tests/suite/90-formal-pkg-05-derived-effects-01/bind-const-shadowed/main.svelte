<script>
	const d = $derived('');
</script>

{d}
{#if true}
	{let d = $derived('')}
	<input bind:value={d} />
{/if}
