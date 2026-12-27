<script>
	import { fork, getAbortSignal } from 'svelte';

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
	globalThis.__formal_pkg_08_async_11_fork_new_content = { evals, write, fork: (ws) => fork(() => write(ws)) };

</script>

<p>
	{#if (s0 ? 1 : 0)}
		{@const n1 = ev(1, () => s0, getAbortSignal())}
		<b>{await q(2, n1, getAbortSignal())}</b>
	{/if}
	<b>{await q(3, 3)}</b>
</p>
