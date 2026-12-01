{#each [1] as item}
	{@const b = item + 1}
	<input bind:value={b} />
{/each}
