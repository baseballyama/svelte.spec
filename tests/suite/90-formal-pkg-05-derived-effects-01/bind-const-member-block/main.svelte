<script>
	const d = $derived({ x: '' });
</script>

{#if true}
	<p><input bind:value={d.x} /></p>
{/if}
