{#snippet s()}
	<button onclick={() => {}}>a</button>
{/snippet}

{#each [1] as x}
	{#if x}
		<p on:click={() => {}}>{x}</p>
	{/if}
{/each}

{@render s()}
