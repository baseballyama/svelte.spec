<script>
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<span>{$effect.pending()}</span>

{#if show}
	{@const value = await new Promise(() => {})}
	<p>{value}</p>
{/if}
