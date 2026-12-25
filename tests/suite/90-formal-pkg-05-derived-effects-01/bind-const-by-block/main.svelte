<script>
	const d = $derived.by(() => '');
</script>

{#if true}
	<p><input bind:value={d} /></p>
{/if}
