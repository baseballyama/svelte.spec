<script>
	const resolvers = [];

	function load(name) {
		console.log(`start ${name}`);
		return new Promise((resolve) => resolvers.push(() => resolve(name)));
	}
</script>

<button onclick={() => resolvers.shift()?.()}>shift</button>

<svelte:boundary>
	<p>{await load('one')}</p>
	<p>{await load('two')}</p>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
