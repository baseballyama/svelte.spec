{#each Array(2)}
	{let ref = $state()}
	{let count = $state(0)}
	<button onclick={() => count++} bind:this={ref}>{count}</button>
	<button onclick={() => ref.click()}>click other</button>
{/each}
