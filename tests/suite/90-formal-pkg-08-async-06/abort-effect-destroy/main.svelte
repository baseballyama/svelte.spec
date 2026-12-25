<script>
	import { getAbortSignal } from 'svelte';
	import Gone from './Gone.svelte';

	let s0 = $state(0);
	let s1 = $state(0);
	let show = $state(true);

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
	// the aborted signals of deriveds that an async expression reads: the derived and its value
	const signals = [];
	const onAbort = (fn) => getAbortSignal().addEventListener('abort', fn);

	const api = (globalThis.__formal_pkg_08_async_06_abort_effect_destroy = {
		calls,
		log,
		signals,
		q,
		run,
		get s0() { return s0; },
		get s1() { return s1; },
		update(writes) {
			if (0 in writes) s0 = writes[0];
			if (1 in writes) s1 = writes[1];
		},
		destroy: () => (show = false),
	});

</script>

<p><b>{s0}</b><b>{await q(0, s0)}</b></p>
{#if show}<Gone {api} />{/if}
