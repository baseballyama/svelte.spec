{#each [1] as item}
	{#if item}
		<button {onclick}>{item}</button>
	{/if}
{/each}

{#snippet s()}
	<input {oninput} />
{/snippet}
{@render s()}
