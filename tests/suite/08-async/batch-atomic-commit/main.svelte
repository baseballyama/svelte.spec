<script>
	let n = $state(0);
	const resolvers = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		resolvers.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => n++}>increment</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{await push(n)}</p>
<p>{await push(n * 10)}</p>
<p>{n}</p>
