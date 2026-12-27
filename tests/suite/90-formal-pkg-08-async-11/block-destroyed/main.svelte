<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);
	let s1 = $state(1);

	// the evaluations with their signals and, for async ones, the function that settles them
	const evals = [];
	function ev(node, value, signal) {
		const e = { node, signal, value: value() };
		evals.push(e);
		return e.value;
	}
	const q = (node, value, signal) => new Promise((resolve) => evals.push({ node, signal, value, resolve }));

	function write(ws) {
		for (const [i, v] of ws) {
			if (i === 0) s0 = v;
			if (i === 1) s1 = v;
		}
	}
	globalThis.__formal_pkg_08_async_11_block_destroyed = { evals, write };

</script>

<p>
	<b>{await q(0, s1)}</b>
	{#if (s1 ? 1 : 0)}
		{@const n2 = ev(2, () => s0, getAbortSignal())}
		<b>{await q(3, n2, getAbortSignal())}</b>
		<u>{ev(4, () => s0, getAbortSignal())}</u>
	{/if}
</p>
