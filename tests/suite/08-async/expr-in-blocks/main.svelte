<script>
	let n = $state(2);
	const get = (value) => Promise.resolve(value);
</script>

<button onclick={() => n++}>more</button>

{#if await get(n % 2 === 0)}
	<p>even</p>
{:else if await get(n === 3)}
	<p>three</p>
{:else}
	<p>odd</p>
{/if}

<ul>
	{#each await get(Array.from({ length: n }, (_, i) => i)) as item (item)}
		<li>{item}</li>
	{/each}
</ul>

{#key await get(n)}
	<span>{n}</span>
{/key}

<div>{@html await get(`<b>${n}</b>`)}</div>
