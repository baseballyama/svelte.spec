<script>
	import { getAbortSignal } from 'svelte';

	let x = $state(0);
	let y = $state(0);
	const pending = new Map();

	function f(a, b) {
		const key = `f(${a},${b})`;
		getAbortSignal().addEventListener('abort', () => console.log(`abort ${key}`));
		console.log(`start ${key}`);
		if (a === 0 && b === 0) return key;
		return new Promise((resolve) => pending.set(key, () => resolve(key)));
	}
</script>

<button onclick={() => (x = 1)}>first</button>
<button onclick={() => (y = 1)}>second</button>
<button onclick={() => pending.get('f(0,1)')()}>f(0,1)</button>
<button onclick={() => pending.get('f(1,1)')()}>f(1,1)</button>

<p>{x} {y} {await f(x, y)}</p>
