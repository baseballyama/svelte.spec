<script>
	let a = $state(1);
	let b = $state(1);

	const resolvers = [];

	function slow(value) {
		if (value === 1) return value;
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}

	$effect(() => {
		console.log(`b ${b}`);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>

<p>{a} {await slow(a)}</p>
<span>{b}</span>
