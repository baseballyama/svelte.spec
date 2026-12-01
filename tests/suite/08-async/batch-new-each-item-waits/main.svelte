<script>
	let items = $state(['a']);
	const resolvers = [];

	function slow(value) {
		if (value === 'a') return value;
		return new Promise((f) => resolvers.push(() => f(value)));
	}
</script>

<button onclick={() => items.push('b')}>add</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<output>
	<span>{items.length}</span>
	{#each items as item}
		<p>{await slow(item)}</p>
	{/each}
</output>
