<script>
	import { getAbortSignal } from 'svelte';

	let x = $state(0);
	const pending = new Map();

	function f(value) {
		getAbortSignal().addEventListener('abort', () => console.log(`abort ${value}`));
		if (value === 0) return value;
		return new Promise((resolve) => pending.set(value, () => resolve(value)));
	}
</script>

<button onclick={() => (x += 1)}>increment</button>
<button onclick={() => pending.get(1)()}>f(1)</button>
<button onclick={() => pending.get(2)()}>f(2)</button>

<p>{x} {await f(x)}</p>
