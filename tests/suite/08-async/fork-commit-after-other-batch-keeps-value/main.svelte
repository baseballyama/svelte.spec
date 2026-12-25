<script>
	import { fork } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const calls = [];

	function load(value) {
		calls.push(value);
		return new Promise((resolve) => pending.push({ value, resolve }));
	}

	export function set(values) {
		if ('a' in values) a = values.a;
		if ('b' in values) b = values.b;
	}
	export function start_fork(values) {
		return fork(() => set(values));
	}
	export function settle(value) {
		const settled = pending.filter((p) => p.value === value);
		pending = pending.filter((p) => p.value !== value);
		for (const p of settled) p.resolve(value);
	}
</script>

<p>{a} {b} {await load(a + b)}</p>
