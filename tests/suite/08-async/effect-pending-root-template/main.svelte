<script>
	let n = $state(0);
	const queue = [];

	function push(value) {
		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		queue.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => n++}>increment</button>
<button onclick={() => queue.shift()?.()}>shift</button>

<p>{await push(n)} {await push(n)}</p>
<span>{$effect.pending()}</span>
