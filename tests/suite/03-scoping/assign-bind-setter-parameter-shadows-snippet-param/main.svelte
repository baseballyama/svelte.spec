{#snippet s(a)}
	<input bind:value={() => a, (a) => (a = 1)} />
{/snippet}

{@render s(1)}
