{#each [1] as item}
	{@const b = item + 1}
	<button onclick={() => b++}>{b}</button>
{/each}
