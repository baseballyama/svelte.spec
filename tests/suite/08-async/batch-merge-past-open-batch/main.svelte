<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];

	function load(key) {
		return new Promise((resolve) => pending.push({ key, resolve }));
	}
	function load_a(value) {
		getAbortSignal();
		return load(`a${value}`);
	}

	export function set(values) {
		if ('a' in values) a = values.a;
		if ('b' in values) b = values.b;
	}
	export function settle(key) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(key);
	}
</script>

<p>{a} {b} {await load_a(a)} {await load(`b${b}`)}</p>
