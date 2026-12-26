<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

	let pending = [];
	export const aborted = [];

	function load(name, value, signal) {
		const key = `${name}(${value})`;
		signal?.addEventListener('abort', () => aborted.push(key));
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	export function set(x, y) {
		a = x;
		b = y;
	}
	export function settle(key, value) {
		const settled = pending.filter((p) => p.key === key);
		pending = pending.filter((p) => p.key !== key);
		for (const p of settled) p.resolve(value);
	}
</script>

{#if a}<u>{await load('x', a, getAbortSignal())}</u>{/if}
<p>{await load('y', b)}</p>
