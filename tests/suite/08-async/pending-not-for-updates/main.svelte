<script>
	let count = $state(0);

	const resolvers = [];

	function slow(value) {
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<svelte:boundary>
	<p>{await slow(count)}</p>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
