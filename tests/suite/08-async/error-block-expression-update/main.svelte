<script>
	let n = $state(0);

	function check(n) {
		return n === 0 ? Promise.resolve(true) : Promise.reject(new Error(`failed ${n}`));
	}
</script>

<button onclick={() => n++}>increment</button>

<svelte:boundary>
	{#if await check(n)}
		<p>ok</p>
	{/if}
	{#each await check(n) ? [n] : [] as item}
		<span>{item}</span>
	{/each}

	{#snippet failed(e)}<p>{e.message}</p>{/snippet}
</svelte:boundary>
