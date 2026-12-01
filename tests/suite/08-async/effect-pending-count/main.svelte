<script>
	let value = $state(0);
	const queue = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		queue.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => value++}>increment</button>
<button onclick={() => queue.shift()?.()}>shift</button>

<svelte:boundary>
	<p>{await push(value)}</p>
	<p>{await push(value)}</p>

	<span>pending: {$effect.pending()}</span>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
