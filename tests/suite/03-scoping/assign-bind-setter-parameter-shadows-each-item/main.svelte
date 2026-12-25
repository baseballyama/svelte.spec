{#each [1] as a}
	<input bind:value={() => a, (a) => (a = 1)} />
{/each}
