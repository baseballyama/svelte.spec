<script>
	const { d } = $derived({ d: '' });
</script>

{#if true}
	<p><input bind:value={d} /></p>
{/if}
