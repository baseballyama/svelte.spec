{#each [{ v: 'item' }] as { v: b, w = typeof b }}
	<i>{typeof b}</i><i>{w}</i>
{/each}
