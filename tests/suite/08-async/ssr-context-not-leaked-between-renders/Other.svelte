<script>
	let { first, second, entered } = $props();
</script>

{#if true}
	{@const value = (await first, entered(), await second)}
	<p>{value}</p>
{/if}
