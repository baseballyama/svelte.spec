<script>
	let count = $state(0);

	const resolvers = [];

	function slow(value) {
		if (value === 0) return value;
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}

	$effect.pre(() => {
		console.log(`pre ${count}`);
	});

	$effect(() => {
		console.log(`effect ${count}`);
	});
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{await slow(count)}</p>
