<script>
	let show = $state(true);
</script>

{#snippet s()}outer{/snippet}

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	{#snippet s()}if{/snippet}
	{#snippet only()}x{/snippet}
	<i>{@render s()}</i>
{/if}
{#snippet wrapper()}
	{#snippet s()}nested{/snippet}
	{#snippet inner()}y{/snippet}
	<b>{@render s()}</b>
{/snippet}
{@render wrapper()}
<p>{@render s()} {typeof only} {typeof inner}</p>
