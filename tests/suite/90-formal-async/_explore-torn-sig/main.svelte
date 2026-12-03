<script>
	import { getAbortSignal } from 'svelte';
	let x = $state(0);
	let y = $state(0);
	const pending = [];
	function f(a, b) {
		const s = getAbortSignal();
		s.onabort = () => console.log('abort ' + a + '-' + b);
		if (a === 0 && b === 0) return '0-0';
		return new Promise((r) => pending.push({ key: `${a}-${b}`, go: () => r(`${a}-${b}`) }));
	}
	globalThis.__pending = pending;
</script>

<button onclick={() => x++}>x</button>
<button onclick={() => y++}>y</button>
<p>{x} {y} {await f(x, y)}</p>
