<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const calls = [];

	function load(key, value) {
		calls.push(key + value);
		return new Promise((resolve) => pending.push({ key: key + value, settle: () => resolve(value) }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	// settles every pending call with this key, in one task
	export function settle(key) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.settle();
	}

	const sum = $derived(await load('sum', (getAbortSignal(), a + b)));
</script>

<p>{a} {b} {await load('total', 2 * a + b + sum)}</p>
