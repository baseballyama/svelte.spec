{#snippet s(p)}
	<button onclick={() => {
		for (p in { a: 1 });
	}}>{p}</button>
{/snippet}

{@render s(1)}
