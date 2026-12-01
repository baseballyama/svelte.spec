<script>
	let a = $state(1);
	let b = $state(2);

	const resolvers = [];

	function add(a, b) {
		if (a === 1) return a + b;
		return new Promise((resolve) => resolvers.push(() => resolve(a + b)));
	}
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{a} + {b} = {await add(a, b)}</p>
