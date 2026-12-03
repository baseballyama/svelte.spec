<script>
	let n = $state(1);
	const resolvers = [];

	function get(value) {
		return new Promise((f) => resolvers.push(() => f(value)));
	}
</script>

<button onclick={() => n++}>+</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<svelte:boundary>
	<span>{$effect.pending()}</span>

	{#await await get(n)}
		<p>loading</p>
	{:then v}
		<p>then {v}</p>
	{/await}

	{#snippet pending()}
		<p>boundary pending</p>
	{/snippet}
</svelte:boundary>
