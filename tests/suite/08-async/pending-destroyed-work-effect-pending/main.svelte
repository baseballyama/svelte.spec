<script>
	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<span>{$effect.pending()}</span>

{#if show}
	<p>{await new Promise(() => {})}</p>
{/if}
