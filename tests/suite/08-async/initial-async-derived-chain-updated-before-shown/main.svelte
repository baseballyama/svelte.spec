<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];

	function load(key, value, signal) {
		return new Promise((resolve) => pending.push({ key: `${key}${value}`, settle: () => resolve(value) }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(key) {
		const settled = pending.filter((p) => key === undefined || p.key === key);
		pending = pending.filter((p) => !settled.includes(p));
		for (const p of settled) p.settle();
		return settled.length;
	}
	export function settle_first() {
		return settle(pending[0]?.key);
	}

	let x = $derived(await load('x', b, getAbortSignal()));
	let y = $derived(await load('y', a + x));
</script>

<p>{a} {b} {await load('z', y)}</p>
