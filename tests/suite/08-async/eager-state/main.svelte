<script>
	let count = $state(0);
	const resolvers = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{count} {$state.eager(count)} {await push(count)}</p>
