{#snippet s()}outer{/snippet}

<div>
	{#snippet s()}inner{/snippet}
	{#snippet only()}x{/snippet}
	{@render s()}
</div>
<p>{@render s()} {typeof only}</p>
