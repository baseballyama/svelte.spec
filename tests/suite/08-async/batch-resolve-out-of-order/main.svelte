<script>
	let count = $state(0);

	const resolvers = [];

	function slow(value) {
		if (value === 0) return value;
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>
<button onclick={() => resolvers.pop()?.()}>pop</button>

<p>{count}: {await slow(count)}</p>
