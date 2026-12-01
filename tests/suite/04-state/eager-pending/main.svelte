<script>
	let count = $state(0);
	const resolvers = [];

	function push(value) {
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => (count += 1)}>{$state.eager(count)}</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<svelte:boundary>
	<p>{await push(count)} {count}</p>

	{#snippet pending()}{/snippet}
</svelte:boundary>
