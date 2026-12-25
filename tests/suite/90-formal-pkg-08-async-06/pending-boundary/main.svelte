<script>
	import Unit1 from './Unit1.svelte';

	let s0 = $state(0);
	let s1 = $state(0);

	// the calls of `q`: the expression, its request, and the function that settles the call
	const calls = [];
	const q = (j, request) => new Promise((resolve) => calls.push([j, request, resolve]));
	// the runs of the effects and deriveds, `[number, run, value]`, and the aborts of their signals, `[number, run]`
	const log = [];
	const count = {};
	function run(i, value, onAbort) {
		const n = (count[i] = (count[i] ?? -1) + 1);
		onAbort?.(() => log.push([i, n]));
		log.push([i, n, value()]);
		return log.at(-1)[2];
	}

	const api = (globalThis.__formal_pkg_08_async_06_pending_boundary = {
		calls,
		log,
		q,
		run,
		get s0() { return s0; },
		get s1() { return s1; },
		update(writes) {
			if (0 in writes) s0 = writes[0];
			if (1 in writes) s1 = writes[1];
		},
	});

</script>

<p><b>{await q(0, s0)}</b></p><u>{$effect.pending()}</u>
<svelte:boundary>
	<Unit1 {api} />
	{#snippet pending()}<i>pend:1</i>{/snippet}
</svelte:boundary>
