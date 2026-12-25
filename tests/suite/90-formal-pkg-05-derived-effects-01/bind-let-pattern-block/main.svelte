<script>
	let { a: [d] } = $derived({ a: [''] });
</script>

{#if true}
	<p><input bind:value={d} /></p>
{/if}
