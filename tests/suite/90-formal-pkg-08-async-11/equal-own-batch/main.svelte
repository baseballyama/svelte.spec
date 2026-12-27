<script>
	import { getAbortSignal } from 'svelte';

	let s0 = $state(0);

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
		}
	}
	globalThis.__formal_pkg_08_async_11_equal_own_batch = { evals, write };

	const n0 = $derived(await q(0, s0, getAbortSignal()));
	const n1 = $derived.by(() => ev(1, () => n0, getAbortSignal()));
</script>

<p>
	<b>{await q(2, n1)}</b>
	<b>{await q(3, s0)}</b>
</p>
