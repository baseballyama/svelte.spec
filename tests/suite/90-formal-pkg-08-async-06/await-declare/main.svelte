<script>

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

	const api = (globalThis.__formal_pkg_08_async_06_await_declare = {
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

	$effect.pre(() => void run(0, () => s0));
	$effect(() => void run(3, () => s0));
	await q(0, 0);
	const d0 = $derived(s0 + s0);
	$effect.pre(() => void run(1, () => s0 + 100));
	$effect(() => void run(4, () => d0));
	await q(1, 1);
	$effect.pre(() => void run(2, () => d0));
	$effect(() => void run(5, () => d0 + s1));
</script>

<p><b>{s0}</b><b>{d0}</b></p>
