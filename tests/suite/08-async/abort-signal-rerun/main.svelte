<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);
	const queue = [];

	function load(value) {
		const signal = getAbortSignal();

		signal.addEventListener('abort', () => {
			console.log(`aborted ${value} ${signal.reason instanceof Error}`);
		});

		if (value === 0) return value;
		const { promise, resolve } = Promise.withResolvers();
		queue.push(() => resolve(value));
		return promise;
	}
</script>

<button onclick={() => count++}>increment</button>
<button onclick={() => queue.pop()?.()}>pop</button>

<p>{await load(count)}</p>
