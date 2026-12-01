<script>
	let ok = $state(true);
</script>

{#if ok}
	{@const a = 1}
	<p>{a}</p>
{:else}
	{@const a = 2}
	<p>{a}</p>
{/if}
