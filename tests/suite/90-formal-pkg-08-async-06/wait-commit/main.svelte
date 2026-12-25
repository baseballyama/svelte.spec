<script>

	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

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

	const api = (globalThis.__formal_pkg_08_async_06_wait_commit = {
		calls,
		log,
		q,
		run,
		get s0() { return s0; },
		get s1() { return s1; },
		get s2() { return s2; },
		update(writes) {
			if (0 in writes) s0 = writes[0];
			if (1 in writes) s1 = writes[1];
			if (2 in writes) s2 = writes[2];
		},
	});

	$effect.pre(() => void run(0, () => s0));
	$effect.pre(() => void run(1, () => s2));
	$effect(() => void run(2, () => s0 + s1));
	$effect(() => void run(3, () => s2));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(0, s0)}</b><b>{await q(1, s0 + s1)}</b></p>
