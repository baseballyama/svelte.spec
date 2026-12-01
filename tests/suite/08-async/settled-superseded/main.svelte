<script>
	import { settled } from 'svelte';

	let count = $state(0);
	const queued = [];

	function push(v) {
		if (!v) return v;
		return new Promise((resolve) => queued.push(() => resolve(v)));
	}

	async function increment() {
		count++;
		await settled();
		console.log(`settled ${count} ${document.querySelector('p').textContent}`);
	}
</script>

<button onclick={increment}>increment</button>
<button onclick={() => queued.pop()?.()}>pop</button>

<p>{await push(count)}</p>
