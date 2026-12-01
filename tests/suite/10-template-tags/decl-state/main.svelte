{#each ['a', 'b'] as name}
	{let count = $state(0)}
	{const label = $derived(name + count)}
	{let raw = $state.raw({ v: 0 })}
	<button onclick={() => { count++; raw = { v: raw.v + 1 }; }}>{label} {raw.v}</button>
{/each}
