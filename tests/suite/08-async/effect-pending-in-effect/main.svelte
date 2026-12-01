<script>
	let value = $state(0);
	const queue = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		queue.push(() => resolve(value));
		return promise;
	}

	$effect(() => {
		console.log(`pending ${$effect.pending()}`);
	});
</script>

<button onclick={() => value++}>increment</button>
<button onclick={() => queue.shift()?.()}>shift</button>

<p>{await push(value)}</p>
